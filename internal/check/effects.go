package check

import (
	"fmt"
	"go/token"
	"go/types"
	"strconv"
	"strings"

	"github.com/myrk-kale/golemm/internal/loader"
)

// Plan contains only fixed constructors, booleans and nonnegative numbers.
// Names and token spellings from Go never become Lean syntax.
type Function struct {
	Package   string `json:",omitempty"`
	Name      string
	Signature Signature
	Plan      string
}

type block []string

// Balance long statement sequences to avoid deep elaborator recursion.
func (b block) plan() string {
	switch len(b) {
	case 0:
		return ".done"
	case 1:
		return b[0]
	}
	half := len(b) / 2
	return "(.seq " + b[:half].plan() + " " + b[half:].plan() + ")"
}

func (c *checker) emit(step string) {
	*c.block = append(*c.block, "("+step+")")
}

func (c *checker) branch(build func()) string {
	parent := c.block
	var nested block
	c.block = &nested
	build()
	c.block = parent
	return nested.plan()
}

func keyTag(prog *loader.Program, t types.Type) string {
	if _, key, ok := prog.MatchOpaqueType(t); ok {
		return strconv.Itoa(loader.OpaqueTag(key))
	}
	u := types.Unalias(t)
	if n, ok := u.(*types.Named); ok {
		return strconv.Itoa(100 + int(n.Obj().Pos()))
	}
	return strconv.Itoa(int(u.(*types.Basic).Kind()))
}

func tag(t types.Type) string { return strconv.Itoa(int(types.Unalias(t).(*types.Basic).Kind())) }

func dataShape(prog *loader.Program, t types.Type) string {
	if isErrorType(t) {
		return "(.atom 99)"
	}
	if _, key, ok := prog.MatchOpaqueType(t); ok {
		return fmt.Sprintf("(.atom %d)", loader.OpaqueTag(key))
	}
	switch x := types.Unalias(t).(type) {
	case *types.Basic:
		if x.Kind() == types.String {
			return ".text"
		}
		return "(.atom " + tag(x) + ")"
	case *types.Array:
		return fmt.Sprintf("(.array %d %s)", x.Len(), dataShape(prog, x.Elem()))
	case *types.Named:
		if b, ok := x.Underlying().(*types.Basic); ok {
			if b.Kind() == types.String {
				return ".text"
			}
			return fmt.Sprintf("(.atom %d)", 100+int(x.Obj().Pos()))
		}
		// A nominal tag is the first component. The remaining right spine
		// contains the fields in declaration order.
		st := x.Underlying().(*types.Struct)
		fields := dataShape(prog, st.Field(st.NumFields()-1).Type())
		for i := st.NumFields() - 2; i >= 0; i-- {
			fields = "(.pair " + dataShape(prog, st.Field(i).Type()) + " " + fields + ")"
		}
		return fmt.Sprintf("(.pair (.atom %d) %s)", 100+int(x.Obj().Pos()), fields)
	default:
		panic("unvalidated data type: " + t.String())
	}
}

func fieldPath(s *types.Struct, index int) []bool {
	out := []bool{true}
	for j := 0; j < index; j++ {
		out = append(out, true)
	}
	if index+1 < s.NumFields() {
		out = append(out, false)
	}
	return out
}

func shape(prog *loader.Program, t types.Type) (string, string) {
	if isErrorType(t) {
		return ".local", "(.atom 99)"
	}
	if ot, key, ok := prog.MatchOpaqueType(t); ok {
		atom := fmt.Sprintf("(.atom %d)", loader.OpaqueTag(key))
		switch ot.Mode {
		case loader.OpaqueConfined:
			return ".cell", atom
		case loader.OpaqueShared:
			return ".channel", atom
		default:
			return ".local", atom
		}
	}
	switch x := types.Unalias(t).(type) {
	case *types.Pointer:
		return ".cell", dataShape(prog, x.Elem())
	case *types.Slice:
		return ".buffer", dataShape(prog, x.Elem())
	case *types.Array:
		return fmt.Sprintf("(.array %d)", x.Len()), dataShape(prog, x.Elem())
	case *types.Chan:
		return ".channel", dataShape(prog, x.Elem())
	case *types.Map:
		return "(.dict " + keyTag(prog, x.Key()) + ")", dataShape(prog, x.Elem())
	case *types.Basic:
		if x.Kind() == types.Int {
			return ".integer", dataShape(prog, x)
		}
		if x.Kind() == types.String {
			return ".text", dataShape(prog, types.Typ[types.Uint8])
		}
	case *types.Named:
		if b, ok := x.Underlying().(*types.Basic); ok && b.Kind() == types.String {
			return ".text", dataShape(prog, types.Typ[types.Uint8])
		}
	}
	return ".local", dataShape(prog, t)
}

func register(prog *loader.Program, v types.Object, thread token.Pos) string {
	kind, elem := shape(prog, v.Type())
	return fmt.Sprintf("⟨%d,%d,⟨%s,%s⟩⟩", thread, v.Pos(), kind, elem)
}

func temporary(prog *loader.Program, v types.Object, pos token.Pos) string {
	kind, elem := shape(prog, v.Type())
	// The fresh name occupies a disjoint range from declaration positions.
	return fmt.Sprintf("⟨0,%d,⟨%s,%s⟩⟩", uint64(pos)+(1<<63), kind, elem)
}

func (c *checker) reg(v types.Object) string { return register(c.prog, v, 0) }
func (c *checker) fresh(v types.Object)      { c.emit(".atom (.fresh " + c.reg(v) + ")") }
func (c *checker) transfer(v types.Object, pos token.Pos) {
	c.emit(".atom (.alias " + c.reg(v) + " " + register(c.prog, v, pos) + ")")
}

func (c *checker) touch(v types.Object, mode string, path []bool, write bool) {
	bits := make([]string, len(path))
	for i, b := range path {
		bits[i] = strconv.FormatBool(b)
	}
	c.emit(fmt.Sprintf(".access %s %s [%s] %t", c.reg(v), mode, strings.Join(bits, ","), write))
}
