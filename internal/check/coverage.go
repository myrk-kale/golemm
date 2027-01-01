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

func isEmptyStruct(t types.Type) bool {
	if t == nil {
		return false
	}
	st, ok := types.Unalias(t).(*types.Struct)
	return ok && st.NumFields() == 0
}

func structRole(prog *loader.Program, t types.Type) (Role, bool) {
	return structRoleSeen(prog, t, nil)
}

func structRoleSeen(prog *loader.Program, t types.Type, seen map[string]bool) (Role, bool) {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || n.Obj().Pkg() == nil {
		return Value, false
	}
	if _, internal := prog.InternalByPkg[n.Obj().Pkg()]; !internal {
		return Value, false
	}
	st, ok := n.Underlying().(*types.Struct)
	if !ok || st.NumFields() == 0 {
		return Value, false
	}
	key := loader.TypeKey(n)
	if seen[key] {
		return Private, true
	}
	if seen == nil {
		seen = make(map[string]bool)
	}
	seen[key] = true
	defer delete(seen, key)

	hasChannel := false
	for i := 0; i < st.NumFields(); i++ {
		fr := roleOfSeen(prog, st.Field(i).Type(), seen)
		switch fr {
		case Private, Callback:
			return Private, true
		case Channel:
			hasChannel = true
		}
	}
	if hasChannel {
		return Channel, true
	}
	return Value, true
}

func roleOf(prog *loader.Program, t types.Type) Role {
	return roleOfSeen(prog, t, nil)
}

func roleOfSeen(prog *loader.Program, t types.Type, seen map[string]bool) Role {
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
	switch u.(type) {
	case *types.Chan:
		return Channel
	case *types.Signature:
		return Callback
	case *types.Pointer, *types.Slice, *types.Map:
		return Private
	}
	if sr, ok := structRoleSeen(prog, u, seen); ok {
		return sr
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
	FuncIndex int `json:"-"`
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
			if x.Op != token.ARROW && x.Op != token.AND {
				return true
			}
		case ast.Stmt, *ast.CallExpr, *ast.IndexExpr, *ast.IndexListExpr, *ast.SelectorExpr, *ast.FuncLit:
		default:
			return true
		}
		c.reject(n, "S19", "unaccounted statement or memory operation")
		return false
	})
}
