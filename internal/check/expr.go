package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strconv"

	"github.com/myrk-kale/golemm/internal/loader"
)

func (c *checker) requireReady(v types.Object, site ast.Node) {
	if v == nil {
		return
	}
	for _, pe := range c.pending {
		if pe.handle == v {
			c.reject(site, "S20", "fallible handle "+v.Name()+" cannot be used before checking "+pe.err.Name()+" == nil")
		}
	}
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
	if !isErrorType(c.info.TypeOf(sel.X)) {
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

func (c *checker) invoke(call *ast.CallExpr, spawn bool, dsts []types.Object) (loader.Boundary, bool) {
	c.visited[call] = true
	if call.Ellipsis.IsValid() {
		c.reject(call, "S12", "expected a direct call")
	}
	var (
		fn       *types.Func
		recvExpr ast.Expr
	)
	switch f := un(call.Fun).(type) {
	case *ast.Ident:
		var ok bool
		fn, ok = c.info.Uses[f].(*types.Func)
		if !ok {
			c.reject(call, "S12", "only declared functions can be called here")
		}
	case *ast.SelectorExpr:
		c.visited[f] = true
		if pkgID, ok := un(f.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				fn, ok = c.info.Uses[f.Sel].(*types.Func)
				if !ok {
					c.reject(call, "S12", "only declared functions can be called here")
				}
				if !c.isInternalPkg(fn.Pkg()) {
					b := c.invokeExternal(call, fn.Pkg().Path(), fn.Name(), fn, nil, spawn, dsts)
					return b, true
				}
				break
			}
		}
		sel := c.info.Selections[f]
		if sel == nil || sel.Kind() != types.MethodVal {
			c.reject(call, "S12", "expected a direct function or method call")
		}
		fn = sel.Obj().(*types.Func)
		recvType := c.info.TypeOf(f.X)
		if c.isInternalPkg(fn.Pkg()) {
			sig := fn.Type().(*types.Signature)
			if !types.Identical(types.Unalias(recvType), types.Unalias(sig.Recv().Type())) {
				c.reject(f.X, "S12", "method receiver must match declared receiver type without implicit addressing")
			}
			recvExpr = f.X
		} else {
			ot, key, ok := c.prog.MatchOpaqueType(recvType)
			if !ok {
				c.reject(call, "S20", "method call on undeclared external type "+recvType.String())
			}
			c.usedOpaques[key] = ot
			symbol := key.Name + "." + fn.Name()
			b := c.invokeExternal(call, key.Package, symbol, fn, f.X, spawn, dsts)
			return b, true
		}
	default:
		c.reject(call, "S12", "expected a direct call")
	}
	if !c.isInternalPkg(fn.Pkg()) {
		c.reject(call, "S12", "only declared functions can be called here")
	}
	sig := fn.Type().(*types.Signature)
	allArgs := make([]ast.Expr, 0, len(call.Args)+1)
	paramTypes := make([]types.Type, 0, sig.Params().Len()+1)
	if recvExpr != nil {
		allArgs = append(allArgs, recvExpr)
		paramTypes = append(paramTypes, sig.Recv().Type())
	}
	allArgs = append(allArgs, call.Args...)
	for i := 0; i < sig.Params().Len(); i++ {
		paramTypes = append(paramTypes, sig.Params().At(i).Type())
	}
	if len(dsts) == 0 {
		if sig.Results().Len() != 0 {
			c.reject(call, "S13", "call result must be assigned")
		}
	} else if sig.Results().Len() != len(dsts) {
		c.reject(call, "S13", "call result count does not match assignment")
	}
	if len(paramTypes) != len(allArgs) {
		c.reject(call, "S13", "call argument count mismatch")
	}
	link := Call{Site: int(call.Pos()), Callee: signatureOf(c.prog, fn), Spawn: spawn}
	for j, arg := range allArgs {
		t := paramTypes[j]
		argType := c.info.TypeOf(arg)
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
		v := c.variable(arg)
		if spawn {
			c.transfer(v, arg.Pos())
		} else {
			c.emit(".atom (.alias " + c.reg(v) + " " + temporary(c.prog, v, arg.Pos()) + ")")
		}
	}
	c.result.Calls = append(c.result.Calls, link)
	return loader.Boundary{}, false
}

func (c *checker) emitArgAlias(arg ast.Expr) {
	c.expr(arg)
	if c.handle(c.info.TypeOf(arg)) {
		v := c.variable(arg)
		c.emit(".atom (.alias " + c.reg(v) + " " + temporary(c.prog, v, arg.Pos()) + ")")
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
			dstType := c.info.TypeOf(n)
			srcType := c.info.TypeOf(n.Args[0])
			c.markTypeVisited(n.Fun)
			if c.isByteSliceType(dstType) && c.isStringType(srcType) {
				c.expr(n.Args[0])
				c.fresh(dst)
				return
			}
			if c.isStringType(dstType) && c.isByteSliceType(srcType) {
				src := c.variable(n.Args[0])
				c.requireReady(src, n.Args[0])
				c.emit(".atom (.alias " + c.reg(src) + " " + temporary(c.prog, src, n.Args[0].Pos()) + ")")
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
			arg := n.Args[0]
			if !c.info.Types[arg].IsType() {
				c.reject(arg, "S12", "constructor requires a type")
			}
			if c.builtin(n) == "new" {
				c.typeExpr(arg, data)
			} else {
				c.typeExpr(arg, anyType)
				switch types.Unalias(c.info.TypeOf(arg)).(type) {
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
					} else if len(n.Args) == 2 && isUnsignedType(c.info.TypeOf(n.Args[1])) {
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
						} else if isUnsignedType(c.info.TypeOf(n.Args[1])) {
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
						} else if isUnsignedType(c.info.TypeOf(n.Args[1])) {
							c.expr(n.Args[1])
						} else {
							c.reject(n.Args[1], "S12", "channel buffer size must be a non-negative constant or unsigned integer")
						}
					}
				default:
					c.reject(arg, "S12", "unsupported make type")
				}
			}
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
			return
		case "copy":
			if len(n.Args) != 2 {
				c.reject(n, "S12", "copy requires destination and source")
			}
			dstSlice := c.variable(n.Args[0])
			c.requireReady(dstSlice, n.Args[0])
			if _, ok := types.Unalias(dstSlice.Type()).(*types.Slice); !ok {
				c.reject(n.Args[0], "S12", "copy destination must be a slice")
			}
			c.emitArgAlias(n.Args[1])
			c.emit(".atom (.alias " + c.reg(dstSlice) + " " + temporary(c.prog, dstSlice, n.Args[0].Pos()) + ")")
		case "len", "cap", "min", "max":
			c.expr(n)
		default:
			c.invoke(n, false, []types.Object{dst})
		}
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := c.variable(n.X)
			c.requireReady(ch, n.X)
			c.touch(ch, ".sync", nil, false)
		} else {
			c.expr(n)
		}
	default:
		c.exprExpect(e, dst.Type())
		if c.handle(dst.Type()) {
			c.emit(".atom (.alias " + c.reg(c.variable(e)) + " " + c.reg(dst) + ")")
			return
		}
	}
	c.fresh(dst)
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
			if !isErrorType(c.info.TypeOf(n)) {
				c.reject(n, "S09", "nil is only allowed for error values")
			}
		case *types.Const:
		case *types.Var:
			if obj.IsField() {
				c.reject(n, "S10", "field requires a base")
			}
			c.requireReady(obj, n)
			if !c.handle(obj.Type()) && !isSequence(obj.Type()) {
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
		default:
			c.reject(n, "S09", "unsupported unary operation")
		}
	case *ast.BinaryExpr:
		switch n.Op {
		case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT,
			token.EQL, token.NEQ, token.LSS, token.GTR, token.LEQ, token.GEQ, token.LAND, token.LOR:
		case token.SHL, token.SHR:
			if !isUnsignedType(c.info.TypeOf(n.Y)) {
				v := c.info.Types[n.Y].Value
				if v == nil || v.Kind() != constant.Int || constant.Sign(v) < 0 {
					c.reject(n.Y, "S09", "shift count must be unsigned or a non-negative integer constant")
				}
			}
		case token.QUO:
			if !isFloatType(c.info.TypeOf(n.X)) {
				v := c.info.Types[n.Y].Value
				if v == nil || v.Kind() != constant.Int || constant.Sign(v) == 0 {
					c.reject(n.Y, "S09", "integer divisor must be a nonzero integer constant")
				}
			}
		case token.REM:
			v := c.info.Types[n.Y].Value
			if v == nil || v.Kind() != constant.Int || constant.Sign(v) == 0 {
				c.reject(n.Y, "S09", "divisor must be a nonzero integer constant")
			}
		default:
			c.reject(n, "S09", "unsupported binary operator")
		}
		if c.handle(c.info.TypeOf(n.X)) || c.handle(c.info.TypeOf(n.Y)) {
			c.reject(n, "S09", "operators accept data only")
		}
		if isErrorType(c.info.TypeOf(n.X)) || isErrorType(c.info.TypeOf(n.Y)) {
			if n.Op != token.EQL && n.Op != token.NEQ {
				c.reject(n, "S09", "error values only support == and != comparisons")
			}
			if isErrorType(c.info.TypeOf(n.X)) {
				c.expr(n.X)
				c.exprExpect(n.Y, c.info.TypeOf(n.X))
			} else {
				c.exprExpect(n.X, c.info.TypeOf(n.Y))
				c.expr(n.Y)
			}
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
			dstType := c.info.TypeOf(n)
			srcType := c.info.TypeOf(n.Args[0])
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
		case "len":
			if len(n.Args) != 1 {
				c.reject(n, "S09", "len requires one variable")
			}
			v := c.variable(n.Args[0])
			c.requireReady(v, n.Args[0])
			if _, ok := types.Unalias(v.Type()).(*types.Map); !ok && !isSequence(v.Type()) {
				c.reject(n, "S09", "len requires a sequence or map")
			}
		case "cap":
			if len(n.Args) != 1 {
				c.reject(n, "S09", "cap requires one variable")
			}
			v := c.variable(n.Args[0])
			c.requireReady(v, n.Args[0])
			if _, ok := types.Unalias(v.Type()).(*types.Chan); !ok && !isSequence(v.Type()) {
				c.reject(n, "S09", "cap requires a sequence or channel")
			}
		case "min", "max":
			if len(n.Args) < 1 {
				c.reject(n, "S09", "min/max requires at least one argument")
			}
			for _, arg := range n.Args {
				if c.handle(c.info.TypeOf(arg)) {
					c.reject(arg, "S09", "min/max accepts pure data only")
				}
				c.expr(arg)
			}
		default:
			c.reject(n, "S09", "only len, cap, min, max, scalar conversions, and guarded err.Error() can be nested in a pure expression")
		}
	case *ast.StarExpr, *ast.IndexExpr:
		c.access(n, false, nil)
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				switch obj := c.info.Uses[n.Sel].(type) {
				case *types.Const:
					if c.isMapKeyType(c.info.TypeOf(n)) || c.isMapKeyType(obj.Type()) || isUntypedBasic(obj.Type()) {
						if ot, key, ok := c.prog.MatchOpaqueType(c.info.TypeOf(n)); ok {
							c.usedOpaques[key] = ot
						}
						return
					}
					c.reject(n, "S09", "only base constants can be referenced across packages")
				case *types.Var:
					c.reject(n, "S20", "external package variables cannot cross the trust boundary")
				default:
					c.reject(n, "S09", "expected a constant or field selection")
				}
			}
		}
		c.access(n, false, nil)
	case *ast.CompositeLit:
		if n.Type == nil {
			c.reject(n, "S09", "missing struct name")
		}
		if sel, ok := un(n.Type).(*ast.SelectorExpr); ok {
			c.visited[sel] = true
		}
		t, ok := c.info.TypeOf(n).(*types.Named)
		if !ok || !c.isInternalPkg(t.Obj().Pkg()) {
			c.reject(n, "S09", "expected a named data struct")
		}
		if _, ok := t.Underlying().(*types.Struct); !ok {
			c.reject(n, "S09", "expected a named data struct")
		}
		for _, element := range n.Elts {
			kv, ok := element.(*ast.KeyValueExpr)
			if !ok {
				c.reject(element, "S09", "struct fields require names")
			}
			c.exprExpect(kv.Value, c.info.TypeOf(kv.Key))
		}
	default:
		c.reject(e, "S09", "expression is outside the subset")
	}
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
		if c.handle(v.Type()) {
			c.reject(n, "S10", "cannot directly read or overwrite handle via field access")
		}
		c.touch(v, ".direct", path, write)
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				c.reject(n, "S20", "external package variables cannot cross the trust boundary")
			}
		}
		if _, _, ok := c.prog.MatchOpaqueType(c.info.TypeOf(n.X)); ok {
			c.reject(n, "S20", "opaque external types do not allow direct field access")
		}
		sel := c.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
			c.reject(n, "S10", "select a direct struct field")
		}
		if sel.Indirect() {
			p := c.variable(n.X)
			c.requireReady(p, n.X)
			pt, ok := types.Unalias(p.Type()).(*types.Pointer)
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
		st, ok := types.Unalias(c.info.TypeOf(n.X)).Underlying().(*types.Struct)
		if !ok {
			c.reject(n, "S10", "select a direct struct field")
		}
		c.access(n.X, write, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		p := c.variable(n.X)
		c.requireReady(p, n.X)
		if _, _, ok := c.prog.MatchOpaqueType(p.Type()); ok {
			c.reject(n, "S20", "opaque external handles cannot be dereferenced")
		}
		if _, ok := types.Unalias(p.Type()).(*types.Pointer); !ok {
			c.reject(n, "S10", "expected a pointer")
		}
		c.touch(p, ".direct", path, write)
	case *ast.IndexExpr:
		a := c.variable(n.X)
		c.requireReady(a, n.X)
		if m, ok := types.Unalias(a.Type()).(*types.Map); ok {
			c.expr(n.Index)
			c.touch(a, "(.lookup "+keyTag(c.prog, m.Key())+")", path, write)
			return
		}
		if !isSequence(a.Type()) || (write && c.isStringType(a.Type())) {
			c.reject(n, "S10", "invalid sequence base")
		}
		if value := c.info.Types[n.Index].Value; value != nil {
			arr, ok := types.Unalias(a.Type()).(*types.Array)
			j, exact := constant.Int64Val(constant.ToInt(value))
			if !ok || !exact || j < 0 || j >= arr.Len() {
				c.reject(n.Index, "S15", "constant indices require an in-bounds array position")
			}
			c.expr(n.Index)
			c.touch(a, "(.constant "+strconv.FormatInt(j, 10)+")", path, write)
		} else {
			i := c.variable(n.Index)
			if i.Type() != types.Typ[types.Int] || !c.facts[pair{i, a}] {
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
