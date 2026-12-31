package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strconv"
)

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

func (c *checker) invoke(call *ast.CallExpr, spawn, result bool) {
	c.visited[call] = true
	if call.Ellipsis.IsValid() {
		c.reject(call, "S12", "expected a direct call")
	}
	var fn *types.Func
	switch f := un(call.Fun).(type) {
	case *ast.Ident:
		var ok bool
		fn, ok = c.info.Uses[f].(*types.Func)
		if !ok {
			c.reject(call, "S12", "only declared functions can be called here")
		}
	case *ast.SelectorExpr:
		c.visited[f] = true
		pkgID, ok := un(f.X).(*ast.Ident)
		if !ok {
			c.reject(call, "S12", "expected a direct call")
		}
		if _, ok := c.info.Uses[pkgID].(*types.PkgName); !ok {
			c.reject(call, "S12", "methods and field calls are outside the subset")
		}
		fn, ok = c.info.Uses[f.Sel].(*types.Func)
		if !ok {
			c.reject(call, "S12", "only declared functions can be called here")
		}
		if !c.isInternalPkg(fn.Pkg()) {
			c.invokeExternal(call, fn, spawn, result)
			return
		}
	default:
		c.reject(call, "S12", "expected a direct call")
	}
	if !c.isInternalPkg(fn.Pkg()) {
		c.reject(call, "S12", "only declared functions can be called here")
	}
	sig := fn.Type().(*types.Signature)
	if (sig.Results().Len() == 1) != result || sig.Results().Len() > 1 || sig.Params().Len() != len(call.Args) {
		c.reject(call, "S13", "call result or argument mismatch")
	}
	link := Call{Site: int(call.Pos()), Callee: signature(fn), Spawn: spawn}
	for j, arg := range call.Args {
		link.Arguments = append(link.Arguments, role(c.info.TypeOf(arg)))
		c.expr(arg)

		t := sig.Params().At(j).Type()
		if !handle(t) {
			continue
		}
		if _, ok := types.Unalias(t).(*types.Chan); spawn && !ok {
			c.reject(arg, "S14", "private references cannot cross a goroutine boundary")
		}
		v := c.variable(arg)
		if spawn {
			c.transfer(v, arg.Pos())
		} else {
			c.emit(".atom (.alias " + reg(v) + " " + temporary(v, arg.Pos()) + ")")
		}
	}
	c.result.Calls = append(c.result.Calls, link)
}

func (c *checker) rhs(e ast.Expr, dst types.Object) {
	c.visited[un(e)] = true
	switch n := un(e).(type) {
	case *ast.CallExpr:
		if n.Ellipsis.IsValid() {
			c.reject(n, "S12", "variadic expansion is not supported")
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
				if len(n.Args) > 2 {
					c.reject(n, "S12", "explicit slice capacity or map size is not allowed")
				}
				if _, ok := c.info.TypeOf(arg).(*types.Map); ok && len(n.Args) != 1 {
					c.reject(n, "S12", "map size is not allowed")
				}
				if len(n.Args) == 2 {
					c.size(n.Args[1], false)
				}
			}
		case "append":
			if len(n.Args) != 2 {
				c.reject(n, "S12", "append exactly one element")
			}
			src := c.variable(n.Args[0])
			c.expr(n.Args[1])
			c.emit(".append " + reg(src) + " " + reg(dst))
			return
		case "len":
			c.expr(n)
		default:
			c.invoke(n, false, true)
		}
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := c.variable(n.X)
			c.touch(ch, ".sync", nil, false)
		} else {
			c.expr(n)
		}
	default:
		c.expr(e)
		if handle(dst.Type()) {
			c.emit(".atom (.alias " + reg(c.variable(e)) + " " + reg(dst) + ")")
			return
		}
	}
	c.fresh(dst)
}

func (c *checker) expr(e ast.Expr) {
	c.visited[un(e)] = true
	switch n := un(e).(type) {
	case *ast.Ident:
		switch obj := c.info.Uses[n].(type) {
		case *types.Const:
			if obj.Name() == "iota" {
				c.reject(n, "S07", "iota is not supported")
			}
		case *types.Var:
			if obj.IsField() {
				c.reject(n, "S10", "field requires a base")
			}
			if !handle(obj.Type()) && !isSequence(obj.Type()) {
				c.touch(obj, ".direct", nil, false)
			}
		default:
			c.reject(n, "S09", "expected a variable or data constant")
		}
	case *ast.BasicLit:
		if n.Kind != token.STRING && (n.Kind != token.INT || !decimal.MatchString(n.Value)) {
			c.reject(n, "S09", "only decimal integers and strings are supported")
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
		case token.QUO, token.REM:
			v := c.info.Types[n.Y].Value
			if v == nil || v.Kind() != constant.Int || constant.Sign(v) == 0 {
				c.reject(n.Y, "S09", "divisor must be a nonzero integer constant")
			}
		default:
			c.reject(n, "S09", "unsupported binary operator")
		}
		if handle(c.info.TypeOf(n.X)) || handle(c.info.TypeOf(n.Y)) {
			c.reject(n, "S09", "operators accept data only")
		}
		c.expr(n.X)
		c.expr(n.Y)
	case *ast.CallExpr:
		if c.builtin(n) != "len" || len(n.Args) != 1 || n.Ellipsis.IsValid() {
			c.reject(n, "S09", "only len(variable) can be nested in a pure expression")
		}
		v := c.variable(n.Args[0])
		if _, ok := v.Type().(*types.Map); !ok && !isSequence(v.Type()) {
			c.reject(n, "S09", "len requires a sequence or map")
		}
	case *ast.StarExpr, *ast.IndexExpr:
		c.access(n, false, nil)
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				switch obj := c.info.Uses[n.Sel].(type) {
				case *types.Const:
					if basic(c.info.TypeOf(n)) || basic(obj.Type()) {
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
		st, ok := t.Underlying().(*types.Struct)
		if !ok || len(n.Elts) != st.NumFields() {
			c.reject(n, "S09", "initialize every field exactly once")
		}
		for _, element := range n.Elts {
			pair, ok := element.(*ast.KeyValueExpr)
			if !ok {
				c.reject(element, "S09", "struct fields require names")
			}
			c.expr(pair.Value)
		}
	default:
		c.reject(e, "S09", "expression is outside the subset")
	}
}

func isSequence(t types.Type) bool {
	t = types.Unalias(t)
	switch t.(type) {
	case *types.Slice, *types.Array:
		return true
	}
	return t == types.Typ[types.String]
}

func (c *checker) access(e ast.Expr, write bool, path []bool) {
	c.visited[un(e)] = true
	switch n := un(e).(type) {
	case *ast.Ident:
		v := c.variable(n)
		if handle(v.Type()) {
			c.reject(n, "S10", "implicit pointer selection is forbidden")
		}
		c.touch(v, ".direct", path, write)
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				c.reject(n, "S20", "external package variables cannot cross the trust boundary")
			}
		}
		sel := c.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || sel.Indirect() || len(sel.Index()) != 1 {
			c.reject(n, "S10", "explicitly dereference pointers before field selection")
		}
		st, ok := types.Unalias(c.info.TypeOf(n.X)).Underlying().(*types.Struct)
		if !ok {
			c.reject(n, "S10", "select a direct struct field")
		}
		c.access(n.X, write, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		p := c.variable(n.X)
		if _, ok := types.Unalias(p.Type()).(*types.Pointer); !ok {
			c.reject(n, "S10", "expected a pointer")
		}
		c.touch(p, ".direct", path, write)
	case *ast.IndexExpr:
		a := c.variable(n.X)
		if m, ok := types.Unalias(a.Type()).(*types.Map); ok {
			c.expr(n.Index)
			c.touch(a, "(.lookup "+tag(m.Key())+")", path, write)
			return
		}
		if !isSequence(a.Type()) || write && types.Unalias(a.Type()) == types.Typ[types.String] {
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
			c.touch(a, "(.index "+reg(i)+")", path, write)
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
