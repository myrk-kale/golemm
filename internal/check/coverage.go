package check

import (
	"go/ast"
	"go/token"
	"go/types"
)

type Role int

const (
	Value Role = iota
	Private
	Channel
)

func role(t types.Type) Role {
	t = types.Unalias(t)
	if _, ok := t.(*types.Chan); ok {
		return Channel
	}
	if handle(t) {
		return Private
	}
	return Value
}

type Signature struct {
	ID         int
	Parameters []Role
	Returns    bool
}

func signature(fn *types.Func) Signature {
	sig := fn.Type().(*types.Signature)
	result := Signature{ID: int(fn.Pos()), Returns: sig.Results().Len() != 0}
	for i := 0; i < sig.Params().Len(); i++ {
		result.Parameters = append(result.Parameters, role(sig.Params().At(i).Type()))
	}
	return result
}

type Call struct {
	Site      int
	Callee    Signature
	Arguments []Role
	Spawn     bool
}

// This traversal is independent of statement recursion. If a new branch
// skips a call or memory operation, absence of a visit blocks approval.
func (c *checker) coverage(f *ast.File) {
	ast.Inspect(f, func(n ast.Node) bool {
		if c.visited[n] {
			return true
		}
		switch x := n.(type) {
		case *ast.BlockStmt:
			return true
		case *ast.StarExpr:
			if c.info.Types[x].IsType() {
				return true
			}
		case *ast.UnaryExpr:
			if x.Op != token.ARROW {
				return true
			}
		case ast.Stmt, *ast.CallExpr, *ast.IndexExpr, *ast.SelectorExpr:
		default:
			return true
		}
		c.reject(n, "S19", "unaccounted statement or memory operation")
		return false
	})
}
