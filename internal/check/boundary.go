package check

import (
	"go/ast"
	"go/types"
	"sort"

	"github.com/myrk-kale/golemm/internal/loader"
)

type ExternalCall struct {
	Site        int
	BoundaryID  int
	Package     string
	Symbol      string
	Arguments   []Role
	ReturnRoles []Role      `json:",omitempty"`
	Callbacks   []Signature `json:",omitempty"`
	Spawn       bool
	FuncIndex   int `json:"-"`
}

func isAnyInterface(t types.Type) bool {
	iface, ok := types.Unalias(t).(*types.Interface)
	return ok && iface.NumMethods() == 0 && iface.IsMethodSet()
}

func (c *checker) isVerifiedDataType(t types.Type) bool {
	if isErrorType(t) {
		return true
	}
	if ot, _, ok := c.prog.MatchOpaqueType(t); ok {
		return ot.Mode == loader.OpaqueValue
	}
	t = types.Unalias(t)
	if basic(t) {
		return true
	}
	switch x := t.(type) {
	case *types.Array:
		return x.Len() > 0 && x.Len() <= (1<<31-1) && c.isVerifiedDataType(x.Elem())
	case *types.Named:
		if !c.isInternalPkg(x.Obj().Pkg()) {
			return false
		}
		if basic(x.Underlying()) {
			return true
		}
		st, ok := x.Underlying().(*types.Struct)
		if !ok || st.NumFields() == 0 {
			return false
		}
		for i := 0; i < st.NumFields(); i++ {
			if !c.isVerifiedDataType(st.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func (c *checker) isVerifiedType(t types.Type) bool {
	if c.isVerifiedDataType(t) {
		return true
	}
	if _, _, ok := c.prog.MatchOpaqueType(t); ok {
		return true
	}
	switch x := types.Unalias(t).(type) {
	case *types.Named:
		if _, ok := structRole(c.prog, x); ok {
			return true
		}
	case *types.Pointer:
		if sr, ok := structRole(c.prog, x.Elem()); ok && sr == Private {
			return true
		}
		return c.isVerifiedDataType(x.Elem())
	case *types.Slice:
		return c.isVerifiedDataType(x.Elem())
	case *types.Map:
		return c.isMapKeyType(x.Key()) && c.isVerifiedDataType(x.Elem())
	case *types.Chan:
		return isEmptyStruct(x.Elem()) || c.isVerifiedDataType(x.Elem())
	}
	return false
}

func (c *checker) inferPureBoundary(pkgPath, symbol string, fn *types.Func) (loader.Boundary, bool) {
	sig := fn.Type().(*types.Signature)
	var modes []loader.ArgMode
	if sig.Recv() != nil {
		if !c.isVerifiedDataType(sig.Recv().Type()) {
			return loader.Boundary{}, false
		}
		modes = append(modes, loader.ArgData)
	}
	nParams := sig.Params().Len()
	for i := 0; i < nParams; i++ {
		pt := types.Unalias(sig.Params().At(i).Type())
		if sig.Variadic() && i == nParams-1 {
			sl, ok := pt.(*types.Slice)
			if !ok {
				return loader.Boundary{}, false
			}
			pt = types.Unalias(sl.Elem())
		}
		if !isAnyInterface(pt) && !c.isVerifiedDataType(pt) {
			return loader.Boundary{}, false
		}
		modes = append(modes, loader.ArgData)
	}
	var rets []loader.RetMode
	for i := 0; i < sig.Results().Len(); i++ {
		rt := sig.Results().At(i).Type()
		if isErrorType(rt) {
			rets = append(rets, loader.RetError)
		} else if c.isVerifiedDataType(rt) {
			rets = append(rets, loader.RetData)
		} else {
			return loader.Boundary{}, false
		}
	}
	return loader.Boundary{
		ID:         loader.BoundaryID(pkgPath, symbol),
		Package:    pkgPath,
		Symbol:     symbol,
		Args:       modes,
		Variadic:   sig.Variadic(),
		Returns:    rets,
		AllowSpawn: false,
		Source:     "inferred",
	}, true
}

func contractArgMode(b loader.Boundary, idx int) (loader.ArgMode, bool) {
	if !b.Variadic {
		if idx >= len(b.Args) {
			return "", false
		}
		return b.Args[idx], true
	}
	if len(b.Args) == 0 {
		return "", false
	}
	if idx < len(b.Args)-1 {
		return b.Args[idx], true
	}
	return b.Args[len(b.Args)-1], true
}

func retModeMatchesRole(m loader.RetMode, r Role) bool {
	switch m {
	case loader.RetData, loader.RetError:
		return r == Value
	case loader.RetFreshHandle, loader.RetFallibleHandle:
		return r == Private
	case loader.RetFreshChannel, loader.RetFallibleChannel, loader.RetFreshShared, loader.RetFallibleShared:
		return r == Channel
	}
	return false
}

// invokeExternal validates an external package function or external opaque-type method call.
// If recvExpr is non-nil, it is prepended as argument 0 and symbol is "Type.Method".
// dsts is nil for statement/go/defer calls, or the LHS targets (nil element = `_` discard).
func (c *checker) invokeExternal(call *ast.CallExpr, pkgPath, symbol string, fn *types.Func, recvExpr ast.Expr, spawn bool, dsts []types.Object, expectedTypes []types.Type) loader.Boundary {
	if call.Ellipsis.IsValid() {
		c.reject(call, "S12", "variadic expansion is not supported")
	}
	key := loader.BoundaryKey{Package: pkgPath, Symbol: symbol}
	contract, ok := c.prog.ExplicitBoundaries[key]
	if !ok {
		inferred, pure := c.inferPureBoundary(pkgPath, symbol, fn)
		if !pure {
			c.reject(call, "S20", "external call "+pkgPath+"."+symbol+" requires an explicit boundary contract")
		}
		contract = inferred
	}

	allArgs := make([]ast.Expr, 0, len(call.Args)+1)
	if recvExpr != nil {
		allArgs = append(allArgs, recvExpr)
	}
	allArgs = append(allArgs, call.Args...)

	if !contract.Variadic {
		if len(allArgs) != len(contract.Args) {
			c.reject(call, "S20", "external call argument count does not match boundary contract")
		}
	} else if len(allArgs) < len(contract.Args)-1 {
		c.reject(call, "S20", "external call has fewer arguments than required by boundary contract")
	}
	if spawn && !contract.AllowSpawn {
		c.reject(call, "S20", "launching external call "+pkgPath+"."+symbol+" requires allow_spawn in boundary contract")
	}

	var sig *types.Signature
	if fn != nil {
		sig = fn.Type().(*types.Signature)
	}
	ext := ExternalCall{
		Site:       int(call.Pos()),
		BoundaryID: contract.ID,
		Package:    pkgPath,
		Symbol:     symbol,
		Spawn:      spawn,
		FuncIndex:  c.currentFunc,
	}

	for j, arg := range allArgs {
		mode, ok := contractArgMode(contract, j)
		if !ok {
			c.reject(arg, "S20", "argument exceeds boundary contract arity")
		}
		if mode == loader.ArgCallback {
			cbFn := c.resolveCallback(arg)
			cbSig := signatureOf(c.prog, cbFn)
			ext.Arguments = append(ext.Arguments, Callback)
			ext.Callbacks = append(ext.Callbacks, cbSig)
			continue
		}
		paramIdx := j
		if recvExpr != nil {
			paramIdx = j - 1
		}
		var paramType types.Type
		if sig != nil && paramIdx >= 0 {
			if sig.Variadic() && paramIdx >= sig.Params().Len()-1 {
				paramType = types.Unalias(sig.Params().At(sig.Params().Len() - 1).Type().(*types.Slice).Elem())
			} else if paramIdx < sig.Params().Len() {
				paramType = types.Unalias(sig.Params().At(paramIdx).Type())
			}
		}
		argType := c.info.TypeOf(arg)
		if c.isNilIdent(arg) && paramType != nil && isErrorType(paramType) {
			argType = paramType
		}
		if !c.isVerifiedType(argType) {
			c.reject(arg, "S20", "argument type cannot cross the trust boundary")
		}
		r := roleOf(c.prog, argType)
		ext.Arguments = append(ext.Arguments, r)
		c.exprExpect(arg, paramType)

		// Parameter type check for empty interface (any): handles cannot be boxed into `any`
		// unless explicitly contracted as borrow or read (e.g. json.Marshal / json.Unmarshal / Rows.Scan).
		if paramType != nil && isAnyInterface(paramType) && r != Value && mode != loader.ArgBorrow && mode != loader.ArgRead {
			c.reject(arg, "S20", "handles cannot be boxed into any across the trust boundary")
		}

		switch mode {
		case loader.ArgData:
			if r != Value {
				c.reject(arg, "S20", "boundary contract requires pure data argument (got handle)")
			}
		case loader.ArgRead:
			if r != Value && r != Private {
				c.reject(arg, "S20", "boundary contract read mode requires data or private handle")
			}
			if r == Private {
				if spawn {
					c.reject(arg, "S14", "private references cannot cross a goroutine boundary")
				}
				c.emitArgTransfer(arg, false)
			}
		case loader.ArgBorrow:
			if r != Private {
				c.reject(arg, "S20", "boundary contract borrow mode requires a private or confined handle")
			}
			if spawn {
				c.reject(arg, "S14", "private references cannot cross a goroutine boundary")
			}
			c.emitArgTransfer(arg, false)
		case loader.ArgChannel, loader.ArgShared:
			if r != Channel {
				c.reject(arg, "S20", "boundary contract requires a channel or shared opaque handle")
			}
			c.emitArgTransfer(arg, spawn)
		default:
			c.reject(arg, "S20", "unsupported boundary argument mode")
		}
	}

	if len(dsts) > 0 {
		if sig != nil && sig.Results().Len() != len(dsts) {
			c.reject(call, "S13", "external call result count does not match assignment")
		}
		if len(contract.Returns) != len(dsts) {
			c.reject(call, "S20", "external call result count does not match boundary contract")
		}
		retRoles := make([]Role, len(dsts))
		for i, dst := range dsts {
			if sig != nil {
				retType := sig.Results().At(i).Type()
				if !c.isVerifiedType(retType) {
					c.reject(call, "S20", "external return type is outside the verified type grammar")
				}
			}
			if dst == nil {
				retRoles[i] = Value
				continue
			}
			rr := roleOf(c.prog, dst.Type())
			if !retModeMatchesRole(contract.Returns[i], rr) {
				c.reject(call, "S20", "external return role does not match boundary contract for "+pkgPath+"."+symbol)
			}
			retRoles[i] = rr
		}
		ext.ReturnRoles = retRoles
	} else if len(expectedTypes) > 0 {
		if hasAnyFallibleRet(contract) {
			c.reject(call, "S20", "fallible external call "+pkgPath+"."+symbol+" must be assigned and checked with err == nil")
		}
		if sig != nil && sig.Results().Len() != len(expectedTypes) {
			c.reject(call, "S13", "external call result count does not match context")
		}
		if len(contract.Returns) != len(expectedTypes) {
			c.reject(call, "S20", "external call result count does not match boundary contract")
		}
		retRoles := make([]Role, len(expectedTypes))
		for i, et := range expectedTypes {
			if sig != nil {
				retType := sig.Results().At(i).Type()
				if !c.isVerifiedType(retType) {
					c.reject(call, "S20", "external return type is outside the verified type grammar")
				}
				if ot, key, ok := c.prog.MatchOpaqueType(retType); ok {
					c.usedOpaques[key] = ot
				}
			}
			rr := roleOf(c.prog, et)
			if !retModeMatchesRole(contract.Returns[i], rr) {
				c.reject(call, "S20", "external return role does not match boundary contract for "+pkgPath+"."+symbol)
			}
			retRoles[i] = rr
		}
		ext.ReturnRoles = retRoles
	}

	c.usedBoundaries[key] = contract
	c.result.ExternalCalls = append(c.result.ExternalCalls, ext)
	return contract
}

func (c *checker) emitArgTransfer(arg ast.Expr, spawn bool) {
	switch a := un(arg).(type) {
	case *ast.Ident:
		v, ok := c.info.ObjectOf(a).(*types.Var)
		if ok && !v.IsField() && c.handle(v.Type()) {
			if spawn {
				c.transfer(v, arg.Pos())
			} else {
				c.emit(".atom (.alias " + c.reg(v) + " " + temporary(c.prog, v, arg.Pos()) + ")")
			}
		}
	case *ast.SelectorExpr:
		if spawn {
			if base, _, ok := c.isStructFieldHandle(a); ok {
				c.transfer(base, a.Pos())
			}
		}
	}
}

func (c *checker) resolveCallback(arg ast.Expr) *types.Func {
	c.visited[un(arg)] = true
	switch n := un(arg).(type) {
	case *ast.Ident:
		fn, ok := c.info.Uses[n].(*types.Func)
		if !ok || !c.isInternalPkg(fn.Pkg()) || fn.Type().(*types.Signature).Recv() != nil {
			c.reject(arg, "S20", "callback argument must be a top-level verified internal function")
		}
		return fn
	case *ast.SelectorExpr:
		c.visited[n] = true
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				fn, ok := c.info.Uses[n.Sel].(*types.Func)
				if !ok || !c.isInternalPkg(fn.Pkg()) {
					c.reject(arg, "S20", "callback argument must be a top-level verified internal function")
				}
				return fn
			}
		}
		sel := c.info.Selections[n]
		if sel == nil || sel.Kind() != types.MethodVal {
			c.reject(arg, "S20", "callback argument must be a top-level function or bound value/shared method")
		}
		fn, ok := sel.Obj().(*types.Func)
		if !ok || !c.isInternalPkg(fn.Pkg()) {
			c.reject(arg, "S20", "callback method must belong to an internal verified package")
		}
		recv := c.variable(n.X)
		c.requireReady(recv, n.X)
		sig := fn.Type().(*types.Signature)
		if !types.Identical(types.Unalias(recv.Type()), types.Unalias(sig.Recv().Type())) {
			c.reject(n.X, "S20", "method callback receiver must match declared receiver type without implicit addressing")
		}
		r := roleOf(c.prog, recv.Type())
		if r == Private {
			c.reject(n.X, "S14", "method callback cannot capture a private or confined receiver; use a value or shared-struct receiver")
		}
		if r == Value && isSequence(recv.Type()) {
			c.reject(n.X, "S20", "method callback receiver cannot be a sequence type")
		}
		if r == Channel {
			c.transfer(recv, n.Pos())
		} else {
			c.touch(recv, ".direct", nil, false)
		}
		return fn
	default:
		c.reject(arg, "S20", "closures cannot be passed as callbacks; use a top-level verified function or bound value/shared method")
		return nil
	}
}

func hasAnyFallibleRet(b loader.Boundary) bool {
	for _, r := range b.Returns {
		switch r {
		case loader.RetFallibleHandle, loader.RetFallibleChannel, loader.RetFallibleShared:
			return true
		}
	}
	return false
}

func (c *checker) finalizeBoundaries() {
	if len(c.usedBoundaries) > 0 {
		out := make([]loader.Boundary, 0, len(c.usedBoundaries))
		for _, b := range c.usedBoundaries {
			out = append(out, b)
		}
		sort.Slice(out, func(i, j int) bool {
			if out[i].Package != out[j].Package {
				return out[i].Package < out[j].Package
			}
			return out[i].Symbol < out[j].Symbol
		})
		c.result.Boundaries = out
	}
	if len(c.usedOpaques) > 0 {
		out := make([]loader.OpaqueType, 0, len(c.usedOpaques))
		for _, o := range c.usedOpaques {
			out = append(out, o)
		}
		sort.Slice(out, func(i, j int) bool {
			if out[i].Package != out[j].Package {
				return out[i].Package < out[j].Package
			}
			if out[i].Name != out[j].Name {
				return out[i].Name < out[j].Name
			}
			return !out[i].Pointer && out[j].Pointer
		})
		c.result.OpaqueTypes = out
	}
}
