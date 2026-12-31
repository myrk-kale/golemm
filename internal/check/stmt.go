package check

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
)

type pair struct{ index, base types.Object }

func (c *checker) kill(id *ast.Ident) types.Object {
	v := c.info.ObjectOf(id)
	if c.locked[v] {
		c.reject(id, "S17", "assignment to a protected loop counter")
	}
	for p := range c.facts {
		if p.index == v || p.base == v {
			delete(c.facts, p)
		}
	}
	return v
}

func (c *checker) stmts(body *ast.BlockStmt) {
	for _, s := range body.List {
		c.statement(s)
	}
}

func (c *checker) statement(s ast.Stmt) {
	c.visited[s] = true
	switch n := s.(type) {
	case *ast.BlockStmt:
		c.stmts(n)
	case *ast.DeclStmt:
		decl, ok := n.Decl.(*ast.GenDecl)
		if !ok || decl.Tok != token.VAR || decl.Lparen.IsValid() || len(decl.Specs) != 1 {
			c.reject(n, "S13", "one local var per declaration")
		}
		v := decl.Specs[0].(*ast.ValueSpec)
		if len(v.Names) != 1 || v.Type == nil || len(v.Values) > 1 {
			c.reject(n, "S13", "expected var name Type with optional initializer")
		}
		id := v.Names[0]
		c.name(id)
		if len(v.Values) == 0 {
			c.typeExpr(v.Type, data)
			c.fresh(c.info.Defs[id])
		} else {
			c.typeExpr(v.Type, anyType)
			c.rhs(v.Values[0], c.info.Defs[id])
		}
	case *ast.AssignStmt:
		if len(n.Lhs) != 1 || len(n.Rhs) != 1 || (n.Tok != token.DEFINE && n.Tok != token.ASSIGN) {
			c.reject(n, "S13", "expected a single assignment")
		}
		if id, ok := un(n.Lhs[0]).(*ast.Ident); ok {
			if n.Tok == token.DEFINE {
				c.name(id)
			}
			c.rhs(n.Rhs[0], c.variable(id))
			c.kill(id)
		} else {
			if n.Tok != token.ASSIGN {
				c.reject(n, "S13", "declarations require an identifier")
			}
			c.expr(n.Rhs[0])
			c.access(n.Lhs[0], true, nil)
		}
	case *ast.IncDecStmt:
		id, ok := un(n.X).(*ast.Ident)
		if !ok {
			c.reject(n, "S13", "only simple integer variables can be incremented")
		}
		c.fresh(c.kill(id))
	case *ast.ExprStmt:
		call, ok := un(n.X).(*ast.CallExpr)
		if !ok {
			c.reject(n, "S13", "expected a direct void call")
		}
		c.invoke(call, false, false)
	case *ast.GoStmt:
		c.invoke(n.Call, true, false)
	case *ast.SendStmt:
		channel := c.variable(n.Chan)
		c.expr(n.Value)
		c.touch(channel, ".sync", nil, true)
	case *ast.ReturnStmt:
		if len(n.Results) > 1 {
			c.reject(n, "S13", "expected at most one return value")
		}
		for _, e := range n.Results {
			c.expr(e)
		}
		clear(c.facts)
		c.emit(".clear")
	case *ast.IfStmt:
		if n.Init != nil {
			c.reject(n, "S16", "if initializer is outside the subset")
		}
		c.expr(n.Cond)
		saved := maps.Clone(c.facts)
		yes := c.branch(func() { c.guard(n.Cond); c.stmts(n.Body) })
		c.facts = saved
		no := ".done"
		if n.Else != nil {
			body, ok := n.Else.(*ast.BlockStmt)
			if !ok {
				c.reject(n.Else, "S16", "else requires a block")
			}
			no = c.branch(func() { c.stmts(body) })
		}
		clear(c.facts)
		c.emit(".choice " + yes + " " + no)
	case *ast.ForStmt:
		c.loop(n)
	default:
		c.reject(s, "S13", "statement is outside the allowed grammar")
	}
}

func zero(e ast.Expr) bool {
	l, ok := un(e).(*ast.BasicLit)
	return ok && l.Kind == token.INT && l.Value == "0"
}

func (c *checker) upper(e ast.Expr) (pair, bool) {
	if e == nil {
		return pair{}, false
	}
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok || cmp.Op != token.LSS {
		return pair{}, false
	}
	id, ok := un(cmp.X).(*ast.Ident)
	if !ok {
		return pair{}, false
	}
	i, ok := c.info.Uses[id].(*types.Var)
	if !ok || i.Type() != types.Typ[types.Int] {
		return pair{}, false
	}
	length, ok := un(cmp.Y).(*ast.CallExpr)
	if !ok || c.builtin(length) != "len" || len(length.Args) != 1 {
		return pair{}, false
	}
	a := c.variable(length.Args[0])
	return pair{i, a}, isSequence(a.Type())
}

func (c *checker) guard(e ast.Expr) {
	both, ok := un(e).(*ast.BinaryExpr)
	if !ok || both.Op != token.LAND {
		return
	}
	low, ok := un(both.X).(*ast.BinaryExpr)
	if !ok || low.Op != token.LEQ || !zero(low.X) {
		return
	}
	id, ok := un(low.Y).(*ast.Ident)
	if !ok {
		return
	}
	if p, ok := c.upper(both.Y); ok && c.info.Uses[id] == p.index {
		c.facts[p] = true
		c.emit(".atom (.guard " + reg(p.index) + " " + reg(p.base) + ")")
	}
}

func (c *checker) loop(n *ast.ForStmt) {
	clear(c.facts)
	c.emit(".clear")
	var body string
	if n.Init == nil && n.Post == nil {
		body = c.branch(func() {
			if n.Cond != nil {
				c.expr(n.Cond)
				c.guard(n.Cond)
			}
			c.stmts(n.Body)
		})
	} else {
		init, ok := n.Init.(*ast.AssignStmt)
		post, inc := n.Post.(*ast.IncDecStmt)
		if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 || !zero(init.Rhs[0]) || !inc || post.Tok != token.INC {
			c.reject(n, "S17", "expected for i := 0; i < len(a); i++")
		}
		c.visited[post] = true
		c.statement(init)
		p, ok := c.upper(n.Cond)
		if !ok || p.index != c.variable(init.Lhs[0]) || p.index != c.variable(post.X) {
			c.reject(n, "S17", "counted loop requires a single counter and sequence")
		}
		c.locked[p.index] = true
		counter := reg(p.index)
		c.emit(".atom (.zero " + counter + ")")
		body = c.branch(func() {
			c.expr(n.Cond)
			c.emit(".atom (.test " + counter + " " + reg(p.base) + ")")
			c.facts[p] = true
			c.stmts(n.Body)
			c.emit(".atom (.inc " + counter + ")")
		})
		delete(c.locked, p.index)
	}
	clear(c.facts)
	c.emit(".loop " + body)
}
