package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"strconv"

	"github.com/myrk-kale/golemm/internal/loader"
)

func (c *checker) requireReady(v types.Object, site ast.Node) {
	if v == nil {
		return
	}
	if c.moved[v] {
		c.reject(site, "S21", "use of moved handle "+v.Name())
	}
	for _, pe := range c.pending {
		if pe.handle == v {
			c.reject(site, "S20", "fallible handle "+v.Name()+" cannot be used before checking "+pe.err.Name()+" == nil")
		}
	}
}

func (c *checker) moveToChan(ch, src types.Object, site ast.Node) {
	c.requireReady(src, site)
	if !c.isPrivateRef(src) || !c.unique[src] {
		c.reject(site, "S21", "handle "+src.Name()+" must be uniquely owned to transfer over a channel")
	}
	c.emit(".atom (.move " + c.reg(ch) + " " + c.reg(src) + ")")
	c.moved[src] = true
	delete(c.unique, src)
	c.killObj(src, site)
}

func (c *checker) transferOut(src types.Object, site ast.Node) {
	c.requireReady(src, site)
	if !c.isPrivateRef(src) || !c.unique[src] {
		c.reject(site, "S21", "handle "+src.Name()+" must be uniquely owned to transfer across boundary")
	}
	c.emit(".atom (.transferOut " + c.reg(src) + ")")
	c.moved[src] = true
	delete(c.unique, src)
	c.killObj(src, site)
}

func (c *checker) exprHasPrivateVarRef(e ast.Expr) bool {
	if e == nil {
		return false
	}
	switch n := un(e).(type) {
	case *ast.Ident:
		if v, ok := c.info.Uses[n].(*types.Var); ok && !v.IsField() {
			return roleOf(c.prog, c.objType(v)) == Private
		}
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			if lit, ok := un(n.X).(*ast.CompositeLit); ok {
				if oc, _, _, ok := c.prog.MatchOpaqueConstructor(c.typeOf(n)); ok {
					provided := make(map[string]ast.Expr, len(lit.Elts))
					providedSet := make(map[string]bool, len(lit.Elts))
					for _, elt := range lit.Elts {
						if kv, ok := elt.(*ast.KeyValueExpr); ok {
							if keyID, ok := kv.Key.(*ast.Ident); ok {
								provided[keyID.Name] = kv.Value
								providedSet[keyID.Name] = true
							}
						}
					}
					_, activeFields := oc.ResolveBoundary(providedSet)
					for _, f := range activeFields {
						if val, ok := provided[f.Name]; ok && c.exprHasPrivateVarRef(val) {
							return true
						}
					}
					return false
				}
			}
			return false
		}
		return c.exprHasPrivateVarRef(n.X)
	case *ast.BinaryExpr:
		return c.exprHasPrivateVarRef(n.X) || c.exprHasPrivateVarRef(n.Y)
	case *ast.SelectorExpr:
		if _, _, _, ok := c.prog.MatchOpaqueField(c.typeOf(n.X), n.Sel.Name); ok {
			return c.exprHasPrivateVarRef(n.X)
		}
		if _, r, ok := c.isStructFieldHandle(n); ok {
			return r == Private
		}
	case *ast.IndexExpr:
		if id, ok := un(n.X).(*ast.Ident); ok {
			if v, ok := c.info.ObjectOf(id).(*types.Var); ok && !v.IsField() {
				if _, isMap := types.Unalias(c.objType(v)).(*types.Map); isMap {
					return c.exprHasPrivateVarRef(n.Index)
				}
			}
		}
	case *ast.CallExpr:
		if c.info.Types[n.Fun].IsType() {
			return len(n.Args) == 1 && c.exprHasPrivateVarRef(n.Args[0])
		}
		if _, ok := c.isErrorMethodCall(n); ok {
			return false
		}
		if cancelExpr, ok := c.isCancelFuncCall(n); ok {
			return c.exprHasPrivateVarRef(cancelExpr)
		}
		switch c.builtin(n) {
		case "make":
			return len(n.Args) == 2 && c.info.Types[un(n.Args[1])].Value == nil && c.exprHasPrivateVarRef(n.Args[1])
		case "min", "max":
			return c.exprsHavePrivateVarRef(n.Args)
		case "":
			baseFun, _ := c.unwrapGenericExpr(n.Fun)
			if sel, ok := baseFun.(*ast.SelectorExpr); ok {
				if s := c.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
					if c.exprHasPrivateVarRef(sel.X) {
						return true
					}
				}
			}
			return c.exprsHavePrivateVarRef(n.Args)
		}
	case *ast.CompositeLit:
		switch types.Unalias(c.typeOf(n)).(type) {
		case *types.Slice:
			return c.exprsHavePrivateVarRef(n.Elts)
		case *types.Map:
			for _, elt := range n.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					if c.exprHasPrivateVarRef(kv.Key) || c.exprHasPrivateVarRef(kv.Value) {
						return true
					}
				}
			}
		case *types.Named:
			for _, elt := range n.Elts {
				if kv, ok := elt.(*ast.KeyValueExpr); ok {
					if c.exprHasPrivateVarRef(kv.Value) {
						return true
					}
				}
			}
		}
	}
	return false
}

func (c *checker) exprsHavePrivateVarRef(exprs []ast.Expr) bool {
	for _, e := range exprs {
		if c.exprHasPrivateVarRef(e) {
			return true
		}
	}
	return false
}

func (c *checker) variable(e ast.Expr) types.Object {
	id, ok := un(e).(*ast.Ident)
	if ok {
		if id.Name == "_" {
			c.reject(id, "S04", "blank identifier is outside the subset")
		}
		if v, ok := c.info.ObjectOf(id).(*types.Var); ok && !v.IsField() {
			return v
		}
	}
	c.reject(e, "S10", "expected a simple variable")
	return nil
}

func (c *checker) builtin(call *ast.CallExpr) string {
	if id, ok := un(call.Fun).(*ast.Ident); ok {
		if fn, ok := c.info.Uses[id].(*types.Builtin); ok {
			return fn.Name()
		}
	}
	return ""
}

func (c *checker) isErrorMethodCall(call *ast.CallExpr) (types.Object, bool) {
	sel, ok := un(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Error" || len(call.Args) != 0 {
		return nil, false
	}
	if !isErrorType(c.typeOf(sel.X)) {
		return nil, false
	}
	id, ok := un(sel.X).(*ast.Ident)
	if !ok {
		return nil, false
	}
	v, ok := c.info.Uses[id].(*types.Var)
	if !ok || v.IsField() {
		return nil, false
	}
	return v, true
}

func (c *checker) isByteSliceType(t types.Type) bool {
	sl, ok := types.Unalias(t).(*types.Slice)
	if !ok {
		return false
	}
	b, ok := types.Unalias(sl.Elem()).(*types.Basic)
	return ok && b.Kind() == types.Uint8
}

func (c *checker) isStringType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	return ok && (b.Kind() == types.String || b.Kind() == types.UntypedString)
}

func (c *checker) isCancelFuncCall(call *ast.CallExpr) (ast.Expr, bool) {
	if len(call.Args) != 0 {
		return nil, false
	}
	ot, key, ok := c.prog.MatchOpaqueType(c.typeOf(call.Fun))
	if !ok || key != (loader.OpaqueKey{Package: "context", Name: "CancelFunc"}) {
		return nil, false
	}
	c.usedOpaques[key] = ot
	return call.Fun, true
}

func (c *checker) isStructFieldHandle(sel *ast.SelectorExpr) (types.Object, Role, bool) {
	s := c.info.Selections[sel]
	if s == nil || s.Kind() != types.FieldVal || len(s.Index()) != 1 {
		return nil, Value, false
	}
	id, ok := un(sel.X).(*ast.Ident)
	if !ok {
		return nil, Value, false
	}
	base, ok := c.info.ObjectOf(id).(*types.Var)
	if !ok || base.IsField() {
		return nil, Value, false
	}
	baseType := types.Unalias(c.objType(base))
	fieldType := c.typeOf(sel)
	if sr, ok := structRole(c.prog, baseType); ok {
		if sr == Channel {
			return base, roleOf(c.prog, fieldType), true
		}
		if sr == Private && c.handle(fieldType) {
			return base, roleOf(c.prog, fieldType), true
		}
	}
	if pt, ok := baseType.(*types.Pointer); ok {
		if sr, ok := structRole(c.prog, pt.Elem()); ok && sr == Private && c.handle(fieldType) {
			return base, roleOf(c.prog, fieldType), true
		}
	}
	return nil, Value, false
}

func (c *checker) isFieldHandleWrite(lhs ast.Expr) (types.Object, types.Type, bool) {
	sel, ok := un(lhs).(*ast.SelectorExpr)
	if !ok {
		return nil, nil, false
	}
	s := c.info.Selections[sel]
	if s == nil || s.Kind() != types.FieldVal || len(s.Index()) != 1 {
		return nil, nil, false
	}
	id, ok := un(sel.X).(*ast.Ident)
	if !ok {
		return nil, nil, false
	}
	base, ok := c.info.ObjectOf(id).(*types.Var)
	if !ok || base.IsField() {
		return nil, nil, false
	}
	baseType := types.Unalias(c.objType(base))
	fieldType := c.typeOf(sel)
	if sr, ok := structRole(c.prog, baseType); ok {
		if sr == Channel {
			c.reject(sel, "S14", "shared struct fields are immutable")
		}
		if sr == Private && c.handle(fieldType) {
			return base, fieldType, true
		}
	}
	if pt, ok := baseType.(*types.Pointer); ok {
		if sr, ok := structRole(c.prog, pt.Elem()); ok {
			if sr == Channel {
				c.reject(sel, "S14", "shared struct fields are immutable")
			}
			if sr == Private && c.handle(fieldType) {
				return base, fieldType, true
			}
		}
	}
	return nil, nil, false
}

func (c *checker) evalOpaqueField(n *ast.SelectorExpr, of loader.OpaqueField) {
	recvType := c.typeOf(n.X)
	if ot, key, ok := c.prog.MatchOpaqueType(recvType); ok {
		c.validateOpaqueTypeArgs(n.X, recvType)
		c.usedOpaques[key] = ot
	}
	retType := c.typeOf(n)
	if !c.isVerifiedType(retType) {
		c.reject(n, "S20", "opaque field type is outside the verified grammar")
	}
	if ot, key, ok := c.prog.MatchOpaqueType(retType); ok {
		c.validateOpaqueTypeArgs(n, retType)
		c.usedOpaques[key] = ot
	}
	c.expr(n.X)
	recvRole := roleOf(c.prog, recvType)
	mode := of.Boundary.Args[0]
	switch mode {
	case loader.ArgBorrow:
		if recvRole != Private {
			c.reject(n.X, "S20", "opaque field requires confined handle receiver")
		}
		c.emitExtArgTransfer(n.X, mode, false)
	case loader.ArgShared, loader.ArgChannel:
		if recvRole != Channel {
			c.reject(n.X, "S20", "opaque field requires shared handle receiver")
		}
		c.emitExtArgTransfer(n.X, mode, false)
	case loader.ArgRead:
		if recvRole == Private {
			c.emitExtArgTransfer(n.X, mode, false)
		}
	case loader.ArgData:
		if recvRole != Value {
			c.reject(n.X, "S20", "opaque field requires data receiver")
		}
	}
	retRole := roleOf(c.prog, retType)
	if !retModeMatchesRole(of.Boundary.Returns[0], retRole) {
		c.reject(n, "S20", "opaque field return role mismatch")
	}
	key := loader.BoundaryKey{Package: of.Boundary.Package, Symbol: of.Boundary.Symbol}
	c.usedBoundaries[key] = of.Boundary
	c.result.ExternalCalls = append(c.result.ExternalCalls, ExternalCall{
		Site:        int(n.Pos()),
		BoundaryID:  of.Boundary.ID,
		Package:     of.Boundary.Package,
		Symbol:      of.Boundary.Symbol,
		Arguments:   []Role{recvRole},
		ReturnRoles: []Role{retRole},
		FuncIndex:   c.currentFunc,
	})
}

func (c *checker) evalReadOnlyGlobal(n *ast.SelectorExpr, b loader.Boundary) {
	retType := c.typeOf(n)
	if !c.isVerifiedType(retType) {
		c.reject(n, "S20", "external global type is outside the verified grammar")
	}
	if ot, key, ok := c.prog.MatchOpaqueType(retType); ok {
		c.validateOpaqueTypeArgs(n, retType)
		c.usedOpaques[key] = ot
	}
	retRole := roleOf(c.prog, retType)
	if len(b.Returns) != 1 || !retModeMatchesRole(b.Returns[0], retRole) {
		c.reject(n, "S20", "external global role mismatch")
	}
	key := loader.BoundaryKey{Package: b.Package, Symbol: b.Symbol}
	c.usedBoundaries[key] = b
	c.result.ExternalCalls = append(c.result.ExternalCalls, ExternalCall{
		Site:        int(n.Pos()),
		BoundaryID:  b.ID,
		Package:     b.Package,
		Symbol:      b.Symbol,
		ReturnRoles: []Role{retRole},
		FuncIndex:   c.currentFunc,
	})
}

func (c *checker) evalOpaqueConstructor(n *ast.UnaryExpr, lit *ast.CompositeLit, oc loader.OpaqueConstructor) {
	c.visited[lit] = true
	if lit.Type != nil {
		c.markTypeVisited(lit.Type)
	}
	retType := c.typeOf(n)
	if ot, key, ok := c.prog.MatchOpaqueType(retType); ok {
		c.validateOpaqueTypeArgs(n, retType)
		c.usedOpaques[key] = ot
	}
	allowed := make(map[string]loader.ConstructorField, len(oc.Fields))
	for _, f := range oc.Fields {
		allowed[f.Name] = f
	}
	provided := make(map[string]ast.Expr, len(lit.Elts))
	providedSet := make(map[string]bool, len(lit.Elts))
	for _, elt := range lit.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			c.reject(elt, "S20", "opaque constructor fields require explicit field names")
		}
		keyID, ok := kv.Key.(*ast.Ident)
		if !ok {
			c.reject(kv.Key, "S20", "opaque constructor field must be an identifier")
		}
		if _, ok := allowed[keyID.Name]; !ok {
			c.reject(kv, "S20", "field "+keyID.Name+" is not permitted in audited constructor "+oc.Package+"."+oc.TypeName)
		}
		if _, dup := provided[keyID.Name]; dup {
			c.reject(kv, "S20", "duplicate field "+keyID.Name+" in opaque constructor")
		}
		provided[keyID.Name] = kv.Value
		providedSet[keyID.Name] = true
	}
	for _, req := range oc.Required {
		if !providedSet[req] {
			c.reject(lit, "S20", "audited constructor "+oc.Package+"."+oc.TypeName+" requires field "+req)
		}
	}
	resolved, activeFields := oc.ResolveBoundary(providedSet)
	ext := ExternalCall{
		Site:       int(n.Pos()),
		BoundaryID: resolved.ID,
		Package:    resolved.Package,
		Symbol:     resolved.Symbol,
		FuncIndex:  c.currentFunc,
	}
	for _, f := range activeFields {
		val, ok := provided[f.Name]
		if !ok {
			if f.Mode != loader.ArgData {
				c.reject(lit, "S20", "omitted non-data field "+f.Name+" in opaque constructor")
			}
			ext.Arguments = append(ext.Arguments, Value)
			continue
		}
		if f.Mode == loader.ArgCallback {
			cbSig := c.resolveCallback(val)
			ext.Arguments = append(ext.Arguments, Callback)
			ext.Callbacks = append(ext.Callbacks, cbSig)
			continue
		}
		argType := c.typeOf(val)
		if !c.isVerifiedType(argType) {
			c.reject(val, "S20", "opaque constructor field type cannot cross the trust boundary")
		}
		r := roleOf(c.prog, argType)
		c.expr(val)
		switch f.Mode {
		case loader.ArgData:
			if r != Value {
				c.reject(val, "S20", "opaque constructor field "+f.Name+" requires pure data")
			}
		case loader.ArgShared, loader.ArgChannel:
			if r != Channel {
				c.reject(val, "S20", "opaque constructor field "+f.Name+" requires a shared handle")
			}
			c.emitExtArgTransfer(val, f.Mode, false)
		case loader.ArgBorrow:
			if r != Private {
				c.reject(val, "S20", "opaque constructor field "+f.Name+" requires a confined handle")
			}
			c.emitExtArgTransfer(val, f.Mode, false)
		case loader.ArgMove:
			if r != Value && r != Private {
				c.reject(val, "S20", "opaque constructor field "+f.Name+" requires data or uniquely owned handle")
			}
			if r == Private {
				c.emitExtArgTransfer(val, f.Mode, false)
			}
		case loader.ArgRead:
			if r != Value && r != Private {
				c.reject(val, "S20", "opaque constructor field "+f.Name+" requires data or confined handle")
			}
			if r == Private {
				c.emitExtArgTransfer(val, f.Mode, false)
			}
		default:
			c.reject(val, "S20", "unsupported constructor field mode")
		}
		ext.Arguments = append(ext.Arguments, r)
	}
	retRole := roleOf(c.prog, retType)
	ext.ReturnRoles = []Role{retRole}
	key := loader.BoundaryKey{Package: resolved.Package, Symbol: resolved.Symbol}
	c.usedBoundaries[key] = resolved
	c.result.ExternalCalls = append(c.result.ExternalCalls, ext)
}

func (c *checker) invoke(call *ast.CallExpr, spawn, allowAlias bool, dsts []types.Object) (loader.Boundary, bool, bool) {
	return c.invokeWithExpected(call, spawn, allowAlias, dsts, nil)
}

func (c *checker) invokeWithExpected(call *ast.CallExpr, spawn, allowAlias bool, dsts []types.Object, expectedTypes []types.Type) (loader.Boundary, bool, bool) {
	c.visited[call] = true
	if call.Ellipsis.IsValid() {
		c.reject(call, "S12", "expected a direct call")
	}
	if cancelExpr, ok := c.isCancelFuncCall(call); ok {
		if len(dsts) != 0 || len(expectedTypes) != 0 {
			c.reject(call, "S13", "context.CancelFunc returns no values")
		}
		b := c.invokeExternal(call, "context", "CancelFunc.Call", nil, cancelExpr, spawn, nil, nil)
		return b, true, false
	}
	baseFun, typeArgExprs := c.unwrapGenericExpr(call.Fun)
	for _, ta := range typeArgExprs {
		c.typeExpr(ta, anyType)
	}
	callSig, _ := c.typeOf(call.Fun).(*types.Signature)
	var (
		fn           *types.Func
		fnIdent      *ast.Ident
		recvExpr     ast.Expr
		calleeSig    Signature
		concreteRecv types.Type
	)
	switch f := baseFun.(type) {
	case *ast.Ident:
		var ok bool
		fn, ok = c.info.Uses[f].(*types.Func)
		if !ok {
			c.reject(call, "S12", "only declared functions can be called here")
		}
		fnIdent = f
	case *ast.SelectorExpr:
		c.visited[f] = true
		if pkgID, ok := un(f.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				fn, ok = c.info.Uses[f.Sel].(*types.Func)
				if !ok {
					c.reject(call, "S12", "only declared functions can be called here")
				}
				if !c.isInternalPkg(fn.Pkg()) {
					extSig := callSig
					if extSig == nil {
						extSig, _ = fn.Type().(*types.Signature)
					}
					b := c.invokeExternal(call, fn.Pkg().Path(), fn.Name(), extSig, nil, spawn, dsts, expectedTypes)
					return b, true, false
				}
				fnIdent = f.Sel
				break
			}
		}
		sel := c.info.Selections[f]
		if sel == nil || sel.Kind() != types.MethodVal {
			c.reject(call, "S12", "expected a direct function or method call")
		}
		fn = sel.Obj().(*types.Func)
		recvType := c.typeOf(f.X)
		if c.isInternalPkg(fn.Pkg()) {
			calleeSig, concreteRecv = c.resolveInternalMethodSig(f.X, fn, recvType)
			if !types.Identical(types.Unalias(recvType), types.Unalias(concreteRecv)) {
				c.reject(f.X, "S12", "method receiver must match declared receiver type without implicit addressing")
			}
			recvExpr = f.X
		} else {
			ot, key, ok := c.prog.MatchOpaqueType(recvType)
			if !ok {
				c.reject(call, "S20", "method call on undeclared external type "+recvType.String())
			}
			c.validateOpaqueTypeArgs(f.X, recvType)
			c.usedOpaques[key] = ot
			symbol := key.Name + "." + fn.Name()
			extSig := callSig
			if extSig == nil {
				extSig, _ = fn.Type().(*types.Signature)
			}
			b := c.invokeExternal(call, key.Package, symbol, extSig, f.X, spawn, dsts, expectedTypes)
			return b, true, false
		}
	default:
		c.reject(call, "S12", "expected a direct call")
	}
	if !c.isInternalPkg(fn.Pkg()) {
		c.reject(call, "S12", "only declared functions can be called here")
	}
	if recvExpr == nil {
		calleeSig = c.resolveInternalFuncSig(call, fn, fnIdent, nil)
	}
	sig := callSig
	if sig == nil {
		sig = fn.Type().(*types.Signature)
	}
	allArgs := make([]ast.Expr, 0, len(call.Args)+1)
	paramTypes := make([]types.Type, 0, sig.Params().Len()+1)
	if recvExpr != nil {
		allArgs = append(allArgs, recvExpr)
		paramTypes = append(paramTypes, concreteRecv)
	}
	allArgs = append(allArgs, call.Args...)
	for i := 0; i < sig.Params().Len(); i++ {
		paramTypes = append(paramTypes, sig.Params().At(i).Type())
	}
	wantResults := len(dsts)
	if wantResults == 0 {
		wantResults = len(expectedTypes)
	}
	if wantResults == 0 {
		if sig.Results().Len() != 0 {
			c.reject(call, "S13", "call result must be assigned")
		}
	} else if sig.Results().Len() != wantResults {
		c.reject(call, "S13", "call result count does not match assignment")
	}
	if len(paramTypes) != len(allArgs) {
		c.reject(call, "S13", "call argument count mismatch")
	}
	aliased := false
	mayAlias := false
	if allowAlias {
		if len(dsts) > 0 {
			hasPrivDst := false
			for _, d := range dsts {
				if d != nil && c.isPrivateRef(d) {
					hasPrivDst = true
					break
				}
			}
			aliased = hasPrivDst && c.exprsHavePrivateVarRef(allArgs)
			mayAlias = aliased
		} else if len(expectedTypes) == 1 {
			mayAlias = roleOf(c.prog, expectedTypes[0]) == Private
		}
	}
	link := Call{Site: int(call.Pos()), Callee: calleeSig, Spawn: spawn, FuncIndex: c.currentFunc}
	for j, arg := range allArgs {
		t := paramTypes[j]
		argType := c.typeOf(arg)
		if c.isNilIdent(arg) && isErrorType(t) {
			argType = t
		}
		link.Arguments = append(link.Arguments, roleOf(c.prog, argType))
		c.exprExpect(arg, t)

		if !c.handle(t) {
			continue
		}
		r := roleOf(c.prog, t)
		if spawn && r != Channel {
			c.reject(arg, "S14", "private references cannot cross a goroutine boundary")
		}
		c.emitArgTransfer(arg, spawn, mayAlias)
	}
	c.result.Calls = append(c.result.Calls, link)
	return loader.Boundary{}, false, aliased
}

func (c *checker) emitArgBorrow(arg ast.Expr) {
	c.expr(arg)
	if c.handle(c.typeOf(arg)) {
		c.emitArgTransfer(arg, false, false)
	}
}

func (c *checker) rhs(e ast.Expr, dst types.Object) {
	c.visited[un(e)] = true
	switch n := un(e).(type) {
	case *ast.CallExpr:
		if n.Ellipsis.IsValid() {
			c.reject(n, "S12", "variadic expansion is not supported")
		}
		if c.info.Types[n.Fun].IsType() {
			if len(n.Args) != 1 {
				c.reject(n, "S09", "type conversion requires one argument")
			}
			dstType := c.typeOf(n)
			srcType := c.typeOf(n.Args[0])
			c.markTypeVisited(n.Fun)
			if c.isByteSliceType(dstType) && c.isStringType(srcType) {
				c.expr(n.Args[0])
				c.fresh(dst)
				return
			}
			if c.isStringType(dstType) && c.isByteSliceType(srcType) {
				src := c.variable(n.Args[0])
				c.requireReady(src, n.Args[0])
				c.borrow(src)
				c.fresh(dst)
				return
			}
			c.expr(n)
			c.fresh(dst)
			return
		}
		if _, ok := c.isErrorMethodCall(n); ok {
			c.expr(n)
			c.fresh(dst)
			return
		}
		switch c.builtin(n) {
		case "make", "new":
			c.checkAllocBuiltin(n)
		case "append":
			if len(n.Args) < 2 {
				c.reject(n, "S12", "append requires at least one element")
			}
			src := c.variable(n.Args[0])
			c.requireReady(src, n.Args[0])
			for _, elem := range n.Args[1:] {
				c.expr(elem)
			}
			c.emit(".append " + c.reg(src) + " " + c.reg(dst))
			if src != dst {
				delete(c.unique, src)
				delete(c.unique, dst)
			}
			delete(c.moved, dst)
			return
		case "copy":
			if len(n.Args) != 2 {
				c.reject(n, "S12", "copy requires destination and source")
			}
			dstSlice := c.variable(n.Args[0])
			c.requireReady(dstSlice, n.Args[0])
			if _, ok := types.Unalias(c.objType(dstSlice)).(*types.Slice); !ok {
				c.reject(n.Args[0], "S12", "copy destination must be a slice")
			}
			c.emitArgBorrow(n.Args[1])
			c.borrow(dstSlice)
		case "len", "cap", "min", "max":
			c.expr(n)
		default:
			contract, isExt, aliased := c.invoke(n, false, true, []types.Object{dst})
			if isExt && hasAnyFallibleRet(contract) {
				c.reject(n, "S20", "fallible external call must be checked against its error")
			}
			c.fresh(dst)
			if !isExt && aliased && c.isPrivateRef(dst) {
				c.markNonUnique(dst)
			}
			return
		}
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := c.variable(n.X)
			c.requireReady(ch, n.X)
			if c.isPrivateRef(dst) {
				c.recvMove(ch, dst)
				return
			}
			c.touch(ch, ".sync", nil, false)
		} else {
			c.expr(n)
		}
	default:
		dstT := c.objType(dst)
		c.exprExpect(e, dstT)
		if c.handle(dstT) {
			switch u := un(e).(type) {
			case *ast.Ident:
				if v, ok := c.info.Uses[u].(*types.Var); ok && !v.IsField() {
					c.aliasTo(v, dst)
					return
				}
			case *ast.SelectorExpr:
				if _, _, ok := c.isStructFieldHandle(u); ok {
					c.fresh(dst)
					if c.isPrivateRef(dst) {
						c.markNonUnique(dst)
					}
					return
				}
			case *ast.CompositeLit:
				if _, ok := types.Unalias(c.typeOf(u)).(*types.Named); ok {
					c.fresh(dst)
					if c.isPrivateRef(dst) && c.exprHasPrivateVarRef(u) {
						c.markNonUnique(dst)
					}
					return
				}
			}
		}
	}
	c.fresh(dst)
}

func (c *checker) checkAllocBuiltin(n *ast.CallExpr) {
	arg := n.Args[0]
	if !c.info.Types[arg].IsType() {
		c.reject(arg, "S12", "constructor requires a type")
	}
	if c.builtin(n) == "new" {
		allocType := c.typeOf(n)
		if ot, key, ok := c.prog.MatchOpaqueType(allocType); ok && ot.Allocatable {
			c.markTypeVisited(arg)
			c.validateOpaqueTypeArgs(arg, allocType)
			c.usedOpaques[key] = ot
		} else {
			c.typeExpr(arg, data)
		}
		return
	}
	c.typeExpr(arg, anyType)
	switch types.Unalias(c.typeOf(arg)).(type) {
	case *types.Slice:
		if len(n.Args) < 2 || len(n.Args) > 3 {
			c.reject(n, "S12", "make slice requires length and optional capacity")
		}
		if c.info.Types[un(n.Args[1])].Value != nil {
			l := c.size(n.Args[1], false)
			if len(n.Args) == 3 {
				capVal := c.size(n.Args[2], false)
				if capVal < l {
					c.reject(n.Args[2], "S12", "slice capacity cannot be smaller than length")
				}
			}
		} else if len(n.Args) == 2 && isUnsignedType(c.typeOf(n.Args[1])) {
			c.expr(n.Args[1])
		} else {
			c.reject(n.Args[1], "S12", "dynamic slice make requires an unsigned length without separate capacity")
		}
	case *types.Map:
		if len(n.Args) > 2 {
			c.reject(n, "S12", "make map takes at most one size hint")
		}
		if len(n.Args) == 2 {
			if c.info.Types[un(n.Args[1])].Value != nil {
				c.size(n.Args[1], false)
			} else if isUnsignedType(c.typeOf(n.Args[1])) {
				c.expr(n.Args[1])
			} else {
				c.reject(n.Args[1], "S12", "map size hint must be a non-negative constant or unsigned integer")
			}
		}
	case *types.Chan:
		if len(n.Args) > 2 {
			c.reject(n, "S12", "make chan takes at most one buffer size")
		}
		if len(n.Args) == 2 {
			if c.info.Types[un(n.Args[1])].Value != nil {
				c.size(n.Args[1], false)
			} else if isUnsignedType(c.typeOf(n.Args[1])) {
				c.expr(n.Args[1])
			} else {
				c.reject(n.Args[1], "S12", "channel buffer size must be a non-negative constant or unsigned integer")
			}
		}
	default:
		c.reject(arg, "S12", "unsupported make type")
	}
}

func (c *checker) isNilIdent(e ast.Expr) bool {
	id, ok := un(e).(*ast.Ident)
	if !ok {
		return false
	}
	_, isNil := c.info.Uses[id].(*types.Nil)
	return isNil
}

func (c *checker) exprExpect(e ast.Expr, expected types.Type) {
	if c.isNilIdent(e) && expected != nil && isErrorType(expected) {
		c.visited[un(e)] = true
		return
	}
	c.expr(e)
}

func (c *checker) expr(e ast.Expr) {
	c.visited[un(e)] = true
	switch n := un(e).(type) {
	case *ast.Ident:
		switch obj := c.info.Uses[n].(type) {
		case *types.Nil:
			if !isErrorType(c.typeOf(n)) {
				c.reject(n, "S09", "nil is only allowed for error values")
			}
		case *types.Const:
		case *types.Var:
			if obj.IsField() {
				c.reject(n, "S10", "field requires a base")
			}
			c.requireReady(obj, n)
			objT := c.objType(obj)
			if !c.handle(objT) && !isSequence(objT) {
				c.touch(obj, ".direct", nil, false)
			}
		default:
			c.reject(n, "S09", "expected a variable, data constant, or error nil")
		}
	case *ast.BasicLit:
		switch n.Kind {
		case token.INT, token.FLOAT, token.CHAR, token.STRING:
		default:
			c.reject(n, "S09", "complex literals are outside the subset")
		}
	case *ast.UnaryExpr:
		switch n.Op {
		case token.ADD, token.SUB, token.NOT, token.XOR:
			c.expr(n.X)
		case token.AND:
			lit, ok := un(n.X).(*ast.CompositeLit)
			if !ok {
				c.reject(n, "S09", "address-of is only allowed for audited opaque constructors")
			}
			oc, ot, key, ok := c.prog.MatchOpaqueConstructor(c.typeOf(n))
			if !ok {
				c.reject(n, "S20", "address-of composite literal requires an audited opaque constructor")
			}
			c.usedOpaques[key] = ot
			c.evalOpaqueConstructor(n, lit, oc)
		default:
			c.reject(n, "S09", "unsupported unary operation")
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT,
			token.EQL, token.NEQ, token.LSS, token.GTR, token.LEQ, token.GEQ, token.LAND, token.LOR:
		case token.SHL, token.SHR:
			if !isUnsignedType(c.typeOf(n.Y)) {
				v := c.info.Types[n.Y].Value
				if v == nil || v.Kind() != constant.Int || constant.Sign(v) < 0 {
					c.reject(n.Y, "S09", "shift count must be unsigned or a non-negative integer constant")
				}
			}
		case token.QUO:
			if !isFloatType(c.typeOf(n.X)) {
				if !c.isSafeIntDivisor(n.Y) {
					c.reject(n.Y, "S09", "integer divisor must be a nonzero constant or guarded variable (d != 0)")
				}
			}
		case token.REM:
			if !c.isSafeIntDivisor(n.Y) {
				c.reject(n.Y, "S09", "divisor must be a nonzero constant or guarded variable (d != 0)")
			}
		default:
			c.reject(n, "S09", "unsupported binary operator")
		}
		xType := c.typeOf(n.X)
		yType := c.typeOf(n.Y)
		if c.handle(xType) || c.handle(yType) {
			c.reject(n, "S09", "operators accept data only")
		}
		if isErrorType(xType) || isErrorType(yType) {
			if n.Op != token.EQL && n.Op != token.NEQ {
				c.reject(n, "S09", "error values only support == and != comparisons")
			}
			if isErrorType(xType) {
				c.expr(n.X)
				c.exprExpect(n.Y, xType)
			} else {
				c.exprExpect(n.X, yType)
				c.expr(n.Y)
			}
			return
		}
		if n.Op == token.LAND {
			savedNonNil := maps.Clone(c.nonNilErrs)
			savedNonZero := maps.Clone(c.nonZero)
			c.expr(n.X)
			if errV, ok := c.recognizeErrCmp(n.X, token.NEQ); ok {
				c.nonNilErrs[errV] = true
			}
			if nzV, ok := c.recognizeNonZero(n.X); ok {
				c.nonZero[nzV] = true
			}
			c.expr(n.Y)
			c.nonNilErrs = savedNonNil
			c.nonZero = savedNonZero
			return
		}
		c.expr(n.X)
		c.expr(n.Y)
	case *ast.CallExpr:
		if n.Ellipsis.IsValid() {
			c.reject(n, "S09", "variadic expansion is not supported")
		}
		if c.info.Types[n.Fun].IsType() {
			if len(n.Args) != 1 {
				c.reject(n, "S09", "type conversion requires one argument")
			}
			dstType := c.typeOf(n)
			srcType := c.typeOf(n.Args[0])
			if c.handle(dstType) || c.handle(srcType) {
				c.reject(n, "S09", "slice/byte conversions must appear on the right-hand side of an assignment")
			}
			if !c.isMapKeyType(dstType) || !c.isMapKeyType(srcType) {
				c.reject(n, "S09", "only scalar data conversions are allowed in expressions")
			}
			c.markTypeVisited(n.Fun)
			if ot, key, ok := c.prog.MatchOpaqueType(dstType); ok {
				c.usedOpaques[key] = ot
			}
			c.expr(n.Args[0])
			return
		}
		if errVar, ok := c.isErrorMethodCall(n); ok {
			sel := un(n.Fun).(*ast.SelectorExpr)
			c.visited[sel] = true
			if !c.nonNilErrs[errVar] {
				c.reject(n, "S09", "calling "+errVar.Name()+".Error() requires a non-nil guard ("+errVar.Name()+" != nil)")
			}
			c.touch(errVar, ".direct", nil, false)
			return
		}
		switch c.builtin(n) {
		case "make", "new":
			c.checkAllocBuiltin(n)
		case "len":
			if len(n.Args) != 1 {
				c.reject(n, "S09", "len requires one variable")
			}
			v := c.variable(n.Args[0])
			c.requireReady(v, n.Args[0])
			vt := c.objType(v)
			if _, ok := types.Unalias(vt).(*types.Map); !ok && !isSequence(vt) {
				c.reject(n, "S09", "len requires a sequence or map")
			}
		case "cap":
			if len(n.Args) != 1 {
				c.reject(n, "S09", "cap requires one variable")
			}
			v := c.variable(n.Args[0])
			c.requireReady(v, n.Args[0])
			vt := c.objType(v)
			if _, ok := types.Unalias(vt).(*types.Chan); !ok && !isSequence(vt) {
				c.reject(n, "S09", "cap requires a sequence or channel")
			}
		case "min", "max":
			if len(n.Args) < 1 {
				c.reject(n, "S09", "min/max requires at least one argument")
			}
			for _, arg := range n.Args {
				if c.handle(c.typeOf(arg)) {
					c.reject(arg, "S09", "min/max accepts pure data only")
				}
				c.expr(arg)
			}
		default:
			retType := c.typeOf(n)
			if retType == nil {
				c.reject(n, "S09", "nested call must return a single value")
			}
			if _, isTuple := retType.(*types.Tuple); isTuple {
				c.reject(n, "S09", "multi-value call cannot be nested in an expression")
			}
			c.invokeWithExpected(n, false, true, nil, []types.Type{retType})
		}
	case *ast.StarExpr, *ast.IndexExpr:
		c.access(n, false, nil)
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if pkgName, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				switch obj := c.info.Uses[n.Sel].(type) {
				case *types.Const:
					selT := c.typeOf(n)
					if c.isMapKeyType(selT) || c.isMapKeyType(obj.Type()) || isUntypedBasic(obj.Type()) {
						if ot, key, ok := c.prog.MatchOpaqueType(selT); ok {
							c.usedOpaques[key] = ot
						}
						return
					}
					c.reject(n, "S09", "only base constants can be referenced across packages")
				case *types.Var:
					if b, ok := c.prog.MatchReadOnlyGlobal(pkgName.Imported().Path(), obj.Name()); ok {
						c.evalReadOnlyGlobal(n, b)
						return
					}
					c.reject(n, "S20", "external package variables cannot cross the trust boundary")
				default:
					c.reject(n, "S09", "expected a constant or field selection")
				}
			}
		}
		if of, ot, key, ok := c.prog.MatchOpaqueField(c.typeOf(n.X), n.Sel.Name); ok {
			c.usedOpaques[key] = ot
			c.evalOpaqueField(n, of)
			return
		}
		if base, _, ok := c.isStructFieldHandle(n); ok {
			c.requireReady(base, n.X)
			c.aliasTemp(base, n.Pos())
			return
		}
		c.access(n, false, nil)
	case *ast.CompositeLit:
		if n.Type == nil {
			c.reject(n, "S09", "composite literal requires an explicit type")
		}
		c.markTypeVisited(n.Type)
		litType := types.Unalias(c.typeOf(n))
		switch lt := litType.(type) {
		case *types.Slice:
			if !c.isVerifiedDataType(lt.Elem()) {
				c.reject(n, "S09", "slice literal element type must be pure data")
			}
			for _, elt := range n.Elts {
				if _, isKV := elt.(*ast.KeyValueExpr); isKV {
					c.reject(elt, "S09", "keyed slice literals are outside the subset")
				}
				c.exprExpect(elt, lt.Elem())
			}
		case *types.Map:
			if !c.isMapKeyType(lt.Key()) || !c.isVerifiedDataType(lt.Elem()) {
				c.reject(n, "S09", "map literal requires base keys and pure data values")
			}
			for _, elt := range n.Elts {
				kv, ok := elt.(*ast.KeyValueExpr)
				if !ok {
					c.reject(elt, "S09", "map literal entries require key: value")
				}
				c.exprExpect(kv.Key, lt.Key())
				c.exprExpect(kv.Value, lt.Elem())
			}
		case *types.Struct:
			if !isEmptyStruct(lt) || len(n.Elts) != 0 {
				c.reject(n, "S09", "only empty struct{} or named struct literals are allowed")
			}
		case *types.Named:
			if !c.isInternalPkg(lt.Obj().Pkg()) {
				c.reject(n, "S09", "expected a named internal struct")
			}
			st, ok := lt.Underlying().(*types.Struct)
			if !ok {
				c.reject(n, "S09", "expected a named internal struct")
			}
			if !c.isVerifiedType(lt) {
				c.reject(n, "S05", "instantiated struct type is outside the verified grammar")
			}
			provided := make(map[string]bool, len(n.Elts))
			for _, element := range n.Elts {
				kv, ok := element.(*ast.KeyValueExpr)
				if !ok {
					c.reject(element, "S09", "struct fields require names")
				}
				if keyID, ok := kv.Key.(*ast.Ident); ok {
					if provided[keyID.Name] {
						c.reject(kv, "S09", "duplicate struct field "+keyID.Name)
					}
					provided[keyID.Name] = true
				}
				ft := c.typeOf(kv.Key)
				c.exprExpect(kv.Value, ft)
				if c.handle(ft) {
					c.emitArgTransfer(kv.Value, false, true)
				}
			}
			for i := 0; i < st.NumFields(); i++ {
				f := st.Field(i)
				if c.handle(f.Type()) && !provided[f.Name()] {
					c.reject(n, "S09", "handle field "+f.Name()+" must be initialized in struct literal")
				}
			}
		default:
			c.reject(n, "S09", "expected a named struct, slice, or map literal")
		}
	default:
		c.reject(e, "S09", "expression is outside the subset")
	}
}

func (c *checker) isSafeIntDivisor(e ast.Expr) bool {
	if v := c.info.Types[e].Value; v != nil && v.Kind() == constant.Int && constant.Sign(v) != 0 {
		return true
	}
	if id, ok := un(e).(*ast.Ident); ok {
		if v, ok := c.info.Uses[id].(*types.Var); ok && !v.IsField() && c.nonZero[v] {
			return true
		}
	}
	return false
}

func isSequence(t types.Type) bool {
	if t == nil {
		return false
	}
	u := types.Unalias(t)
	switch u.(type) {
	case *types.Slice, *types.Array:
		return true
	}
	if b, ok := u.Underlying().(*types.Basic); ok && b.Kind() == types.String {
		return true
	}
	return false
}

func (c *checker) access(e ast.Expr, write bool, path []bool) {
	c.visited[un(e)] = true
	switch n := un(e).(type) {
	case *ast.Ident:
		v := c.variable(n)
		c.requireReady(v, n)
		vt := c.objType(v)
		if c.handle(vt) {
			if sr, ok := structRole(c.prog, vt); ok && sr == Private && len(path) > 0 {
				c.touch(v, ".direct", path, write)
				return
			}
			if sr, ok := structRole(c.prog, vt); ok && sr == Channel {
				c.reject(n, "S14", "shared struct fields are immutable")
			}
			c.reject(n, "S10", "cannot directly read or overwrite handle via field access")
		}
		c.touch(v, ".direct", path, write)
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				c.reject(n, "S20", "external package variables cannot cross the trust boundary")
			}
		}
		if _, _, ok := c.prog.MatchOpaqueType(c.typeOf(n.X)); ok {
			c.reject(n, "S20", "opaque external types do not allow direct field access")
		}
		sel := c.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
			c.reject(n, "S10", "select a direct struct field")
		}
		if sel.Indirect() {
			p := c.variable(n.X)
			c.requireReady(p, n.X)
			pt, ok := types.Unalias(c.objType(p)).(*types.Pointer)
			if !ok {
				c.reject(n, "S10", "expected a pointer to a data struct")
			}
			st, ok := types.Unalias(pt.Elem()).Underlying().(*types.Struct)
			if !ok {
				c.reject(n, "S10", "select a direct struct field")
			}
			c.touch(p, ".direct", append(fieldPath(st, sel.Index()[0]), path...), write)
			return
		}
		st, ok := types.Unalias(c.typeOf(n.X)).Underlying().(*types.Struct)
		if !ok {
			c.reject(n, "S10", "select a direct struct field")
		}
		c.access(n.X, write, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		p := c.variable(n.X)
		c.requireReady(p, n.X)
		pt := c.objType(p)
		if _, _, ok := c.prog.MatchOpaqueType(pt); ok {
			c.reject(n, "S20", "opaque external handles cannot be dereferenced")
		}
		if _, ok := types.Unalias(pt).(*types.Pointer); !ok {
			c.reject(n, "S10", "expected a pointer")
		}
		c.touch(p, ".direct", path, write)
	case *ast.IndexExpr:
		a := c.variable(n.X)
		c.requireReady(a, n.X)
		at := c.objType(a)
		if m, ok := types.Unalias(at).(*types.Map); ok {
			c.expr(n.Index)
			c.touch(a, "(.lookup "+keyTag(c.prog, m.Key())+")", path, write)
			return
		}
		if !isSequence(at) || (write && c.isStringType(at)) {
			c.reject(n, "S10", "invalid sequence base")
		}
		if value := c.info.Types[n.Index].Value; value != nil {
			j, exact := constant.Int64Val(constant.ToInt(value))
			if arr, ok := types.Unalias(at).(*types.Array); ok {
				if !exact || j < 0 || j >= arr.Len() {
					c.reject(n.Index, "S15", "constant indices require an in-bounds array position")
				}
				c.expr(n.Index)
				c.touch(a, "(.constant "+strconv.FormatInt(j, 10)+")", path, write)
			} else if exact && j == 0 && zero(n.Index) {
				if !c.nonEmpty[a] {
					c.reject(n.Index, "S15", "indexing element 0 requires a non-empty guard (len("+a.Name()+") > 0)")
				}
				c.expr(n.Index)
				c.touch(a, "(.index "+zeroRegister(a)+")", path, write)
			} else {
				c.reject(n.Index, "S15", "constant indices require an in-bounds array position or guarded index 0")
			}
		} else {
			i := c.variable(n.Index)
			if c.objType(i) != types.Typ[types.Int] || !c.facts[pair{i, a}] {
				c.reject(n.Index, "S15", "missing current bound: 0 <= "+i.Name()+" && "+i.Name()+" < len("+a.Name()+")")
			}
			c.touch(a, "(.index "+c.reg(i)+")", path, write)
		}
	case *ast.CompositeLit:
		if write {
			c.reject(n, "S11", "invalid assignment destination")
		}
		c.expr(n)
	default:
		c.reject(e, "S11", "invalid access path")
	}
}
