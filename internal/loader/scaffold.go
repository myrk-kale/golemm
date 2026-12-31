package loader

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/types"
	"io"
	"os"
	"sort"
)

// ScaffoldBoundaries inspects external types, field reads, and calls used by
// the package at dir and produces a deterministic golemm.boundaries.json draft.
// Every newly generated entry is marked with "review_required": true so golemm
// fails closed until a human audits and approves each trust-boundary contract.
func ScaffoldBoundaries(dir, target string, opts Options) ([]byte, int, error) {
	prog, err := Load(dir, target, Options{})
	if err != nil {
		return nil, 0, err
	}
	var existing boundaryFileJSON
	existingPath := opts.BoundaryFile
	if existingPath != "" {
		raw, err := os.ReadFile(existingPath)
		if err != nil && !os.IsNotExist(err) {
			return nil, 0, err
		}
		if len(raw) > 0 {
			dec := json.NewDecoder(bytes.NewReader(raw))
			dec.DisallowUnknownFields()
			if err := dec.Decode(&existing); err != nil {
				return nil, 0, fmt.Errorf("parse existing boundary file %s: %w", existingPath, err)
			}
			if err := dec.Decode(&struct{}{}); !errors.Is(err, io.EOF) {
				return nil, 0, fmt.Errorf("trailing data in existing boundary file %s", existingPath)
			}
		}
	}

	knownOpaques := StdlibOpaqueTypes()
	for _, spec := range existing.OpaqueTypes {
		knownOpaques[OpaqueKey{Package: spec.Package, Name: spec.Name, Pointer: spec.Pointer}] = OpaqueType{
			Package: spec.Package, Name: spec.Name, Pointer: spec.Pointer, Mode: spec.Mode, Source: "manifest",
		}
	}
	knownFields := StdlibOpaqueFields()
	for _, spec := range existing.OpaqueFields {
		knownFields[OpaqueFieldKey{Package: spec.Package, TypeName: spec.TypeName, Field: spec.Field}] = OpaqueField{
			Package: spec.Package, TypeName: spec.TypeName, Field: spec.Field,
		}
	}
	knownContracts := StdlibBoundaries()
	for _, spec := range existing.Contracts {
		knownContracts[BoundaryKey{Package: spec.Package, Symbol: spec.Symbol}] = Boundary{
			Package: spec.Package, Symbol: spec.Symbol, Source: "manifest",
		}
	}

	newOpaques := make(map[OpaqueKey]opaqueSpecJSON)
	newFields := make(map[OpaqueFieldKey]opaqueFieldSpecJSON)
	newContracts := make(map[BoundaryKey]boundarySpecJSON)

	isInternal := func(pkg *types.Package) bool {
		if pkg == nil {
			return false
		}
		_, ok := prog.InternalByPkg[pkg]
		return ok
	}
	isErr := func(t types.Type) bool {
		return t != nil && types.Identical(types.Unalias(t), types.Universe.Lookup("error").Type())
	}
	isBasic := func(t types.Type) bool {
		if t == nil {
			return false
		}
		b, ok := types.Unalias(t).(*types.Basic)
		if !ok {
			return false
		}
		k := b.Kind()
		return (k >= types.Bool && k <= types.Uint64) || k == types.Float32 || k == types.Float64 || k == types.String
	}

	var inspectType func(t types.Type)
	inspectType = func(t types.Type) {
		if t == nil || isErr(t) || isBasic(t) {
			return
		}
		u := types.Unalias(t)
		ptr := false
		if pt, ok := u.(*types.Pointer); ok {
			ptr = true
			u = types.Unalias(pt.Elem())
		}
		switch x := u.(type) {
		case *types.Named:
			if x.Obj() == nil || x.Obj().Pkg() == nil || isInternal(x.Obj().Pkg()) {
				return
			}
			pkgPath := x.Obj().Pkg().Path()
			if pkgPath == "unsafe" || pkgPath == "C" {
				return
			}
			key := OpaqueKey{Package: pkgPath, Name: x.Obj().Name(), Pointer: ptr}
			if _, ok := knownOpaques[key]; ok {
				return
			}
			mode := OpaqueConfined
			if !ptr && isBasic(x.Underlying()) {
				mode = OpaqueValue
			}
			newOpaques[key] = opaqueSpecJSON{
				Package:        pkgPath,
				Name:           x.Obj().Name(),
				Pointer:        ptr,
				Mode:           mode,
				ReviewRequired: true,
			}
		case *types.Slice:
			inspectType(x.Elem())
		case *types.Array:
			inspectType(x.Elem())
		case *types.Map:
			inspectType(x.Key())
			inspectType(x.Elem())
		case *types.Chan:
			inspectType(x.Elem())
		}
	}

	classifyArg := func(t types.Type) ArgMode {
		if t == nil || isErr(t) || isBasic(t) {
			return ArgData
		}
		u := types.Unalias(t)
		if _, ok := u.(*types.Signature); ok {
			return ArgCallback
		}
		if _, ok := u.(*types.Chan); ok {
			return ArgChannel
		}
		ptr := false
		base := u
		if pt, ok := u.(*types.Pointer); ok {
			ptr = true
			base = types.Unalias(pt.Elem())
		}
		if n, ok := base.(*types.Named); ok && n.Obj() != nil && n.Obj().Pkg() != nil {
			key := OpaqueKey{Package: n.Obj().Pkg().Path(), Name: n.Obj().Name(), Pointer: ptr}
			if ot, ok := knownOpaques[key]; ok {
				switch ot.Mode {
				case OpaqueValue:
					return ArgData
				case OpaqueShared:
					return ArgShared
				default:
					return ArgBorrow
				}
			}
			if ospec, ok := newOpaques[key]; ok {
				if ospec.Mode == OpaqueValue {
					return ArgData
				}
				return ArgBorrow
			}
		}
		switch u.(type) {
		case *types.Slice, *types.Map, *types.Pointer, *types.Interface:
			if iface, ok := u.(*types.Interface); ok && iface.NumMethods() == 0 {
				return ArgData
			}
			return ArgBorrow
		}
		return ArgData
	}

	classifyRet := func(t types.Type, fallible bool) RetMode {
		if t == nil || isBasic(t) {
			return RetData
		}
		if isErr(t) {
			return RetError
		}
		u := types.Unalias(t)
		if _, ok := u.(*types.Chan); ok {
			if fallible {
				return RetFallibleChannel
			}
			return RetFreshChannel
		}
		ptr := false
		base := u
		if pt, ok := u.(*types.Pointer); ok {
			ptr = true
			base = types.Unalias(pt.Elem())
		}
		if n, ok := base.(*types.Named); ok && n.Obj() != nil && n.Obj().Pkg() != nil {
			key := OpaqueKey{Package: n.Obj().Pkg().Path(), Name: n.Obj().Name(), Pointer: ptr}
			if ot, ok := knownOpaques[key]; ok {
				switch ot.Mode {
				case OpaqueValue:
					return RetData
				case OpaqueShared:
					if fallible {
						return RetFallibleShared
					}
					return RetFreshShared
				default:
					if fallible {
						return RetFallibleHandle
					}
					return RetFreshHandle
				}
			}
			if ospec, ok := newOpaques[key]; ok && ospec.Mode == OpaqueValue {
				return RetData
			}
		}
		switch u.(type) {
		case *types.Slice, *types.Map, *types.Pointer, *types.Interface:
			if fallible {
				return RetFallibleHandle
			}
			return RetFreshHandle
		}
		return RetData
	}

	isPureSig := func(sig *types.Signature, hasRecv bool) bool {
		if hasRecv && classifyArg(sig.Recv().Type()) != ArgData {
			return false
		}
		for i := 0; i < sig.Params().Len(); i++ {
			pt := types.Unalias(sig.Params().At(i).Type())
			if sig.Variadic() && i == sig.Params().Len()-1 {
				if sl, ok := pt.(*types.Slice); ok {
					pt = types.Unalias(sl.Elem())
				}
			}
			if classifyArg(pt) != ArgData {
				return false
			}
		}
		for i := 0; i < sig.Results().Len(); i++ {
			rt := sig.Results().At(i).Type()
			rm := classifyRet(rt, false)
			if rm != RetData && rm != RetError {
				return false
			}
		}
		return true
	}

	for _, pkg := range prog.Packages {
		info := pkg.Info
		for _, tv := range info.Types {
			if tv.Type != nil {
				inspectType(tv.Type)
			}
		}
		for _, obj := range info.Defs {
			if obj != nil && obj.Type() != nil {
				inspectType(obj.Type())
			}
		}
		for _, file := range pkg.Files {
			ast.Inspect(file, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.CallExpr:
					sel, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr)
					if !ok {
						return true
					}
					if pkgID, ok := ast.Unparen(sel.X).(*ast.Ident); ok {
						if _, ok := info.Uses[pkgID].(*types.PkgName); ok {
							fn, ok := info.Uses[sel.Sel].(*types.Func)
							if !ok || fn.Pkg() == nil || isInternal(fn.Pkg()) {
								return true
							}
							pkgPath := fn.Pkg().Path()
							if pkgPath == "unsafe" || pkgPath == "C" {
								return true
							}
							sig := fn.Type().(*types.Signature)
							for i := 0; i < sig.Params().Len(); i++ {
								inspectType(sig.Params().At(i).Type())
							}
							for i := 0; i < sig.Results().Len(); i++ {
								inspectType(sig.Results().At(i).Type())
							}
							bkey := BoundaryKey{Package: pkgPath, Symbol: fn.Name()}
							if _, ok := knownContracts[bkey]; ok || isPureSig(sig, false) {
								return true
							}
							newContracts[bkey] = buildContractSpec(pkgPath, fn.Name(), sig, false, classifyArg, classifyRet)
							return true
						}
					}
					if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
						fn, ok := s.Obj().(*types.Func)
						if !ok || fn.Pkg() == nil || isInternal(fn.Pkg()) {
							return true
						}
						recvType := info.TypeOf(sel.X)
						inspectType(recvType)
						u := types.Unalias(recvType)
						if pt, ok := u.(*types.Pointer); ok {
							u = types.Unalias(pt.Elem())
						}
						named, ok := u.(*types.Named)
						if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
							return true
						}
						pkgPath := named.Obj().Pkg().Path()
						sym := named.Obj().Name() + "." + fn.Name()
						bkey := BoundaryKey{Package: pkgPath, Symbol: sym}
						sig := fn.Type().(*types.Signature)
						for i := 0; i < sig.Params().Len(); i++ {
							inspectType(sig.Params().At(i).Type())
						}
						for i := 0; i < sig.Results().Len(); i++ {
							inspectType(sig.Results().At(i).Type())
						}
						if _, ok := knownContracts[bkey]; ok || isPureSig(sig, true) {
							return true
						}
						newContracts[bkey] = buildContractSpec(pkgPath, sym, sig, true, classifyArg, classifyRet)
					}
				case *ast.SelectorExpr:
					if s := info.Selections[x]; s != nil && s.Kind() == types.FieldVal {
						recvType := info.TypeOf(x.X)
						u := types.Unalias(recvType)
						if pt, ok := u.(*types.Pointer); ok {
							u = types.Unalias(pt.Elem())
						}
						named, ok := u.(*types.Named)
						if !ok || named.Obj() == nil || named.Obj().Pkg() == nil || isInternal(named.Obj().Pkg()) {
							return true
						}
						pkgPath := named.Obj().Pkg().Path()
						fkey := OpaqueFieldKey{Package: pkgPath, TypeName: named.Obj().Name(), Field: x.Sel.Name}
						if _, ok := knownFields[fkey]; ok {
							return true
						}
						fieldType := info.TypeOf(x)
						inspectType(fieldType)
						rm := classifyRet(fieldType, false)
						newFields[fkey] = opaqueFieldSpecJSON{
							Package:        pkgPath,
							TypeName:       named.Obj().Name(),
							Field:          x.Sel.Name,
							ReceiverMode:   classifyArg(recvType),
							Return:         rm,
							ReviewRequired: true,
						}
					}
				}
				return true
			})
		}
	}

	out := boundaryFileJSON{
		OpaqueTypes:  append([]opaqueSpecJSON(nil), existing.OpaqueTypes...),
		OpaqueFields: append([]opaqueFieldSpecJSON(nil), existing.OpaqueFields...),
		Contracts:    append([]boundarySpecJSON(nil), existing.Contracts...),
	}
	for _, spec := range newOpaques {
		out.OpaqueTypes = append(out.OpaqueTypes, spec)
	}
	for _, spec := range newFields {
		out.OpaqueFields = append(out.OpaqueFields, spec)
	}
	for _, spec := range newContracts {
		out.Contracts = append(out.Contracts, spec)
	}
	sort.Slice(out.OpaqueTypes, func(i, j int) bool {
		if out.OpaqueTypes[i].Package != out.OpaqueTypes[j].Package {
			return out.OpaqueTypes[i].Package < out.OpaqueTypes[j].Package
		}
		if out.OpaqueTypes[i].Name != out.OpaqueTypes[j].Name {
			return out.OpaqueTypes[i].Name < out.OpaqueTypes[j].Name
		}
		return !out.OpaqueTypes[i].Pointer && out.OpaqueTypes[j].Pointer
	})
	sort.Slice(out.OpaqueFields, func(i, j int) bool {
		if out.OpaqueFields[i].Package != out.OpaqueFields[j].Package {
			return out.OpaqueFields[i].Package < out.OpaqueFields[j].Package
		}
		if out.OpaqueFields[i].TypeName != out.OpaqueFields[j].TypeName {
			return out.OpaqueFields[i].TypeName < out.OpaqueFields[j].TypeName
		}
		return out.OpaqueFields[i].Field < out.OpaqueFields[j].Field
	})
	sort.Slice(out.Contracts, func(i, j int) bool {
		if out.Contracts[i].Package != out.Contracts[j].Package {
			return out.Contracts[i].Package < out.Contracts[j].Package
		}
		return out.Contracts[i].Symbol < out.Contracts[j].Symbol
	})

	data, err := json.MarshalIndent(out, "", "  ")
	if err != nil {
		return nil, 0, err
	}
	added := len(newOpaques) + len(newFields) + len(newContracts)
	return append(data, '\n'), added, nil
}

func buildContractSpec(
	pkgPath, symbol string,
	sig *types.Signature,
	hasRecv bool,
	classifyArg func(types.Type) ArgMode,
	classifyRet func(types.Type, bool) RetMode,
) boundarySpecJSON {
	var args []ArgMode
	if hasRecv {
		args = append(args, classifyArg(sig.Recv().Type()))
	}
	nParams := sig.Params().Len()
	for i := 0; i < nParams; i++ {
		pt := types.Unalias(sig.Params().At(i).Type())
		if sig.Variadic() && i == nParams-1 {
			if sl, ok := pt.(*types.Slice); ok {
				pt = types.Unalias(sl.Elem())
			}
		}
		args = append(args, classifyArg(pt))
	}
	hasErr := false
	for i := 0; i < sig.Results().Len(); i++ {
		if types.Identical(types.Unalias(sig.Results().At(i).Type()), types.Universe.Lookup("error").Type()) {
			hasErr = true
		}
	}
	var rets []RetMode
	for i := 0; i < sig.Results().Len(); i++ {
		rets = append(rets, classifyRet(sig.Results().At(i).Type(), hasErr))
	}
	return boundarySpecJSON{
		Package:        pkgPath,
		Symbol:         symbol,
		Args:           args,
		Variadic:       sig.Variadic(),
		Returns:        rets,
		ReviewRequired: true,
	}
}
