package check

import (
	"fmt"
	"go/token"
	"go/types"
	"strconv"
	"strings"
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

func tag(t types.Type) string { return strconv.Itoa(int(types.Unalias(t).(*types.Basic).Kind())) }

func dataShape(t types.Type) string {
	switch x := types.Unalias(t).(type) {
	case *types.Basic:
		if x.Kind() == types.String {
			return ".text"
		}
		return "(.atom " + tag(x) + ")"
	case *types.Array:
		return fmt.Sprintf("(.array %d %s)", x.Len(), dataShape(x.Elem()))
	case *types.Named:
		// A nominal tag is the first component. The remaining right spine
		// contains the fields in declaration order.
		st := x.Underlying().(*types.Struct)
		fields := dataShape(st.Field(st.NumFields() - 1).Type())
		for i := st.NumFields() - 2; i >= 0; i-- {
			fields = "(.pair " + dataShape(st.Field(i).Type()) + " " + fields + ")"
		}
		return fmt.Sprintf("(.pair (.atom %d) %s)", 100+int(x.Obj().Pos()), fields)
	default:
		panic("unvalidated data type")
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

func shape(t types.Type) (string, types.Type) {
	switch x := types.Unalias(t).(type) {
	case *types.Pointer:
		return ".cell", x.Elem()
	case *types.Slice:
		return ".buffer", x.Elem()
	case *types.Array:
		return fmt.Sprintf("(.array %d)", x.Len()), x.Elem()
	case *types.Chan:
		return ".channel", x.Elem()
	case *types.Map:
		return "(.dict " + tag(x.Key()) + ")", x.Elem()
	case *types.Basic:
		if x.Kind() == types.Int {
			return ".integer", x
		}
		if x.Kind() == types.String {
			return ".text", types.Typ[types.Uint8]
		}
	}
	return ".local", t
}

func register(v types.Object, thread token.Pos) string {
	kind, t := shape(v.Type())
	return fmt.Sprintf("⟨%d,%d,⟨%s,%s⟩⟩", thread, v.Pos(), kind, dataShape(t))
}

func temporary(v types.Object, pos token.Pos) string {
	kind, t := shape(v.Type())
	// The fresh name occupies a disjoint range from declaration positions.
	return fmt.Sprintf("⟨0,%d,⟨%s,%s⟩⟩", uint64(pos)+(1<<63), kind, dataShape(t))
}
func reg(v types.Object) string         { return register(v, 0) }
func (c *checker) fresh(v types.Object) { c.emit(".atom (.fresh " + reg(v) + ")") }
func (c *checker) transfer(v types.Object, pos token.Pos) {
	c.emit(".atom (.alias " + reg(v) + " " + register(v, pos) + ")")
}

func (c *checker) touch(v types.Object, mode string, path []bool, write bool) {
	bits := make([]string, len(path))
	for i, b := range path {
		bits[i] = strconv.FormatBool(b)
	}
	c.emit(fmt.Sprintf(".access %s %s [%s] %t", reg(v), mode, strings.Join(bits, ","), write))
}
