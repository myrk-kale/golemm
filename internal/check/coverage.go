package check

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/myrk-kale/golemm/internal/loader"
)

type Role int

const (
	Value Role = iota
	Private
	Channel
	Callback
)

func isErrorType(t types.Type) bool {
	if t == nil {
		return false
	}
	return types.Identical(types.Unalias(t), types.Universe.Lookup("error").Type())
}

func roleOf(prog *loader.Program, t types.Type) Role {
	if t == nil {
		return Value
	}
	if isErrorType(t) {
		return Value
	}
	if ot, _, ok := prog.MatchOpaqueType(t); ok {
		switch ot.Mode {
		case loader.OpaqueValue:
			return Value
		case loader.OpaqueConfined:
			return Private
		case loader.OpaqueShared:
			return Channel
		}
	}
	u := types.Unalias(t)
	if _, ok := u.(*types.Chan); ok {
		return Channel
	}
	if _, ok := u.(*types.Signature); ok {
		return Callback
	}
	if isHandle(prog, u) {
		return Private
	}
	return Value
}

type Signature struct {
	ID         int
	Parameters []Role
	Returns    bool
}

func signatureOf(prog *loader.Program, fn *types.Func) Signature {
	sig := fn.Type().(*types.Signature)
	result := Signature{ID: int(fn.Pos()), Returns: sig.Results().Len() != 0}
	if sig.Recv() != nil {
		result.Parameters = append(result.Parameters, roleOf(prog, sig.Recv().Type()))
	}
	for i := 0; i < sig.Params().Len(); i++ {
		result.Parameters = append(result.Parameters, roleOf(prog, sig.Params().At(i).Type()))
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
