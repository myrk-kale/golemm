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
		if isEmptyStruct(x.Elem()) {
			return true
		}
		return c.isVerifiedType(x.Elem()) && roleOf(c.prog, x.Elem()) != Channel
	}
	return false
}

func (c *checker) inferPureBoundary(pkgPath, symbol string, sig *types.Signature, recvType types.Type) (loader.Boundary, bool) {
	if sig == nil {
		return loader.Boundary{}, false
	}
	var modes []loader.ArgMode
	if recvType != nil {
		if !c.isVerifiedDataType(recvType) {
			return loader.Boundary{}, false
		}
		modes = append(modes, loader.ArgData)
	} else if sig.Recv() != nil {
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
func (c *checker) invokeExternal(call *ast.CallExpr, pkgPath, symbol string, sig *types.Signature, recvExpr ast.Expr, spawn bool, dsts []types.Object, expectedTypes []types.Type) loader.Boundary {
	if call.Ellipsis.IsValid() {
		c.reject(call, "S12", "variadic expansion is not supported")
	}
	key := loader.BoundaryKey{Package: pkgPath, Symbol: symbol}
	contract, ok := c.prog.ExplicitBoundaries[key]
	if !ok {
		var recvType types.Type
		if recvExpr != nil {
			recvType = c.typeOf(recvExpr)
		}
		inferred, pure := c.inferPureBoundary(pkgPath, symbol, sig, recvType)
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
			cbSig := c.resolveCallback(arg)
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
		argType := c.typeOf(arg)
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
		// unless explicitly contracted as borrow, read, or move.
		if paramType != nil && isAnyInterface(paramType) && r != Value && mode != loader.ArgBorrow && mode != loader.ArgRead && mode != loader.ArgMove {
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
				c.emitExtArgTransfer(arg, mode, false)
			}
		case loader.ArgBorrow:
			if r != Private {
				c.reject(arg, "S20", "boundary contract borrow mode requires a private or confined handle")
			}
			if spawn {
				c.reject(arg, "S14", "private references cannot cross a goroutine boundary")
			}
			c.emitExtArgTransfer(arg, mode, false)
		case loader.ArgMove:
			if r != Value && r != Private {
				c.reject(arg, "S20", "boundary contract move mode requires data or a uniquely owned private handle")
			}
			if r == Private {
				if spawn {
					c.reject(arg, "S14", "private references cannot cross a goroutine boundary")
				}
				c.emitExtArgTransfer(arg, mode, false)
			}
		case loader.ArgChannel, loader.ArgShared:
			if r != Channel {
				c.reject(arg, "S20", "boundary contract requires a channel or shared opaque handle")
			}
			c.emitExtArgTransfer(arg, mode, spawn)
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
				if ot, okey, ok := c.prog.MatchOpaqueType(retType); ok {
					c.validateOpaqueTypeArgs(call, retType)
					c.usedOpaques[okey] = ot
				}
			}
			if dst == nil {
				retRoles[i] = Value
				continue
			}
			rr := roleOf(c.prog, c.objType(dst))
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
				if ot, okey, ok := c.prog.MatchOpaqueType(retType); ok {
					c.validateOpaqueTypeArgs(call, retType)
					c.usedOpaques[okey] = ot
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

func (c *checker) emitArgTransfer(arg ast.Expr, spawn, mayAlias bool) {
	switch a := un(arg).(type) {
	case *ast.Ident:
		v, ok := c.info.ObjectOf(a).(*types.Var)
		if ok && !v.IsField() && c.handle(c.objType(v)) {
			c.requireReady(v, a)
			if spawn {
				c.transfer(v, arg.Pos())
			} else if mayAlias {
				c.aliasTemp(v, arg.Pos())
			} else {
				c.borrow(v)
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

func (c *checker) emitExtArgTransfer(arg ast.Expr, mode loader.ArgMode, spawn bool) {
	switch a := un(arg).(type) {
	case *ast.Ident:
		v, ok := c.info.ObjectOf(a).(*types.Var)
		if ok && !v.IsField() && c.handle(c.objType(v)) {
			c.requireReady(v, a)
			if spawn {
				c.transfer(v, arg.Pos())
			} else if mode == loader.ArgMove && c.isPrivateRef(v) {
				c.transferOut(v, a)
			} else {
				c.borrow(v)
			}
			return
		}
	case *ast.SelectorExpr:
		if spawn {
			if base, _, ok := c.isStructFieldHandle(a); ok {
				c.transfer(base, a.Pos())
				return
			}
		}
	}
	if mode == loader.ArgMove && roleOf(c.prog, c.typeOf(arg)) == Private {
		if c.exprHasPrivateVarRef(arg) {
			c.reject(arg, "S21", "moved argument cannot alias an existing local private handle; pass a unique variable or fresh allocation")
		}
	}
}

func (c *checker) resolveCallback(arg ast.Expr) Signature {
	u := un(arg)
	c.visited[u] = true
	if lit, ok := u.(*ast.FuncLit); ok {
		return c.resolveClosureCallback(lit)
	}
	baseExpr, typeArgExprs := c.unwrapGenericExpr(u)
	for _, ta := range typeArgExprs {
		c.typeExpr(ta, anyType)
	}
	switch n := baseExpr.(type) {
	case *ast.Ident:
		fn, ok := c.info.Uses[n].(*types.Func)
		if !ok || !c.isInternalPkg(fn.Pkg()) || fn.Type().(*types.Signature).Recv() != nil {
			c.reject(arg, "S20", "callback argument must be a top-level verified internal function, bound value/shared method, or pure/shared closure")
		}
		return c.resolveInternalFuncSig(arg, fn, n, nil)
	case *ast.SelectorExpr:
		c.visited[n] = true
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				fn, ok := c.info.Uses[n.Sel].(*types.Func)
				if !ok || !c.isInternalPkg(fn.Pkg()) {
					c.reject(arg, "S20", "callback argument must be a top-level verified internal function")
				}
				return c.resolveInternalFuncSig(arg, fn, n.Sel, nil)
			}
		}
		sel := c.info.Selections[n]
		if sel == nil || sel.Kind() != types.MethodVal {
			c.reject(arg, "S20", "callback argument must be a top-level function, bound value/shared method, or pure/shared closure")
		}
		fn, ok := sel.Obj().(*types.Func)
		if !ok || !c.isInternalPkg(fn.Pkg()) {
			c.reject(arg, "S20", "callback method must belong to an internal verified package")
		}
		recv := c.variable(n.X)
		c.requireReady(recv, n.X)
		recvT := c.objType(recv)
		cbSig, concreteRecv := c.resolveInternalMethodSig(n.X, fn, recvT)
		if !types.Identical(types.Unalias(recvT), types.Unalias(concreteRecv)) {
			c.reject(n.X, "S20", "method callback receiver must match declared receiver type without implicit addressing")
		}
		r := roleOf(c.prog, recvT)
		if r == Private {
			c.reject(n.X, "S14", "method callback cannot capture a private or confined receiver; use a value or shared-struct receiver")
		}
		if r == Value && isSequence(recvT) {
			c.reject(n.X, "S20", "method callback receiver cannot be a sequence type")
		}
		if r == Channel {
			c.transfer(recv, n.Pos())
		} else {
			c.touch(recv, ".direct", nil, false)
		}
		return cbSig
	default:
		c.reject(arg, "S20", "callback must be a top-level verified function, bound value/shared method, or pure/shared closure")
		return Signature{}
	}
}

func (c *checker) resolveClosureCallback(lit *ast.FuncLit) Signature {
	c.visited[lit] = true
	c.visited[lit.Type] = true
	captures := c.collectClosureCaptures(lit)
	var paramRoles []Role
	for _, capVar := range captures {
		c.requireReady(capVar.obj, lit)
		capT := c.objType(capVar.obj)
		r := roleOf(c.prog, capT)
		if r == Private || r == Callback {
			c.reject(lit, "S14", "closure cannot capture private handle or callback variable "+capVar.obj.Name())
		}
		if !c.isEffectivelyFinal(capVar.obj, lit) {
			c.reject(lit, "S14", "closure capture "+capVar.obj.Name()+" must be effectively final (single assignment, never mutated)")
		}
		if r == Channel {
			c.transfer(capVar.obj, capVar.pos)
		} else if !isSequence(capT) {
			c.touch(capVar.obj, ".direct", nil, false)
		}
		paramRoles = append(paramRoles, r)
	}
	sig := c.typeOf(lit).(*types.Signature)
	for i := 0; i < sig.Params().Len(); i++ {
		paramRoles = append(paramRoles, roleOf(c.prog, sig.Params().At(i).Type()))
	}
	sigID := loader.ClosureSigID(lit.Pos(), c.monoKey)
	cbSig := Signature{
		ID:         sigID,
		Parameters: paramRoles,
		Returns:    sig.Results().Len() != 0,
	}
	name := "closure@" + c.fs.PositionFor(lit.Pos(), false).String()
	if c.monoKey != "" {
		name += "[" + c.monoKey + "]"
	}
	c.pendingClosures = append(c.pendingClosures, pendingClosure{
		lit:       lit,
		captures:  captures,
		sigID:     sigID,
		name:      name,
		pkg:       c.pkg,
		pkgPath:   c.pkgPath,
		info:      c.info,
		typeEnv:   c.typeEnv,
		monoKey:   c.monoKey,
		monoDepth: c.monoDepth,
	})
	return cbSig
}

func (c *checker) collectClosureCaptures(lit *ast.FuncLit) []capturedVar {
	seen := make(map[types.Object]bool)
	var captures []capturedVar
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := c.info.Uses[id].(*types.Var)
		if !ok || v.IsField() {
			return true
		}
		if v.Pos() >= lit.Pos() && v.Pos() < lit.End() {
			return true
		}
		if v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
			return true
		}
		if !seen[v] {
			seen[v] = true
			captures = append(captures, capturedVar{obj: v, pos: id.Pos()})
		}
		return true
	})
	return captures
}

func (c *checker) isEffectivelyFinal(target types.Object, lit *ast.FuncLit) bool {
	if countWrites(c.info, lit.Body, target) > 0 {
		return false
	}
	if c.currentBody == nil {
		return true
	}
	writes := countWrites(c.info, c.currentBody, target)
	if target.Pos() < c.currentBody.Pos() {
		return writes == 0
	}
	return writes <= 1
}

func countWrites(info *types.Info, root ast.Node, target types.Object) int {
	if root == nil {
		return 0
	}
	count := 0
	ast.Inspect(root, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.ValueSpec:
			for _, id := range x.Names {
				if info.ObjectOf(id) == target {
					count++
				}
			}
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if id := baseVarIdent(lhs); id != nil && info.ObjectOf(id) == target {
					count++
				}
			}
		case *ast.IncDecStmt:
			if id := baseVarIdent(x.X); id != nil && info.ObjectOf(id) == target {
				count++
			}
		case *ast.RangeStmt:
			if id, ok := un(x.Key).(*ast.Ident); ok && info.ObjectOf(id) == target {
				count++
			}
			if id, ok := un(x.Value).(*ast.Ident); ok && info.ObjectOf(id) == target {
				count++
			}
		}
		return true
	})
	return count
}

func (c *checker) unwrapGenericExpr(e ast.Expr) (ast.Expr, []ast.Expr) {
	switch x := un(e).(type) {
	case *ast.IndexExpr:
		if !c.info.Types[x].IsType() {
			c.visited[x] = true
			return un(x.X), []ast.Expr{x.Index}
		}
	case *ast.IndexListExpr:
		if !c.info.Types[x].IsType() {
			c.visited[x] = true
			return un(x.X), x.Indices
		}
	}
	return un(e), nil
}

func (c *checker) resolveInternalFuncSig(site ast.Node, fn *types.Func, fnIdent *ast.Ident, _ types.Type) Signature {
	origFn := fn.Origin()
	origSig := origFn.Type().(*types.Signature)
	tp := origSig.TypeParams()
	if tp == nil || tp.Len() == 0 {
		return signatureOf(c.prog, origFn)
	}
	inst, ok := c.info.Instances[fnIdent]
	if !ok || inst.TypeArgs == nil || inst.TypeArgs.Len() != tp.Len() {
		c.reject(site, "S07", "unresolved generic function instantiation for "+origFn.Name())
	}
	targs := make([]types.Type, tp.Len())
	env := make(map[*types.TypeParam]types.Type, tp.Len())
	for i := 0; i < tp.Len(); i++ {
		ta := c.subst(inst.TypeArgs.At(i))
		if loader.HasTypeParam(ta) || !c.isVerifiedType(ta) {
			c.reject(site, "S05", "generic type argument "+ta.String()+" is outside the verified grammar")
		}
		targs[i] = ta
		env[tp.At(i)] = ta
	}
	return c.enqueueMono(site, origFn, targs, env)
}

func (c *checker) resolveInternalMethodSig(site ast.Node, fn *types.Func, concreteRecv types.Type) (Signature, types.Type) {
	origFn := fn.Origin()
	origSig := origFn.Type().(*types.Signature)
	rtp := origSig.RecvTypeParams()
	if rtp == nil || rtp.Len() == 0 {
		return signatureOf(c.prog, origFn), origSig.Recv().Type()
	}
	u := types.Unalias(concreteRecv)
	if pt, ok := u.(*types.Pointer); ok {
		u = types.Unalias(pt.Elem())
	}
	named, ok := u.(*types.Named)
	if !ok || named.TypeArgs() == nil || named.TypeArgs().Len() != rtp.Len() {
		c.reject(site, "S07", "unresolved generic method instantiation for "+origFn.Name())
	}
	targs := make([]types.Type, rtp.Len())
	env := make(map[*types.TypeParam]types.Type, rtp.Len())
	for i := 0; i < rtp.Len(); i++ {
		ta := c.subst(named.TypeArgs().At(i))
		if loader.HasTypeParam(ta) || !c.isVerifiedType(ta) {
			c.reject(site, "S05", "generic receiver type argument "+ta.String()+" is outside the verified grammar")
		}
		targs[i] = ta
		env[rtp.At(i)] = ta
	}
	sig := c.enqueueMono(site, origFn, targs, env)
	return sig, loader.SubstType(origSig.Recv().Type(), env)
}

func (c *checker) enqueueMono(site ast.Node, origFn *types.Func, targs []types.Type, env map[*types.TypeParam]types.Type) Signature {
	if _, ok := c.genericDecls[origFn]; !ok {
		c.reject(site, "S07", "missing internal generic declaration for "+origFn.FullName())
	}
	if c.monoDepth+1 > maxMonoDepth {
		c.reject(site, "S07", "monomorphization depth limit exceeded (polymorphic recursion)")
	}
	sigID := loader.MonoSigID(origFn, targs)
	monoKey := formatGenericName(origFn.FullName(), targs)
	if !c.monoSeen[monoKey] {
		c.monoSeen[monoKey] = true
		c.monoQueue = append(c.monoQueue, monoItem{
			origFn:  origFn,
			targs:   targs,
			typeEnv: env,
			sigID:   sigID,
			monoKey: monoKey,
			depth:   c.monoDepth + 1,
		})
	}
	origSig := origFn.Type().(*types.Signature)
	subSig := loader.SubstType(origSig, env).(*types.Signature)
	out := Signature{ID: sigID, Returns: subSig.Results().Len() != 0}
	if subSig.Recv() != nil {
		out.Parameters = append(out.Parameters, roleOf(c.prog, subSig.Recv().Type()))
	}
	for i := 0; i < subSig.Params().Len(); i++ {
		out.Parameters = append(out.Parameters, roleOf(c.prog, subSig.Params().At(i).Type()))
	}
	return out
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
