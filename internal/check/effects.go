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
		return strconv.Itoa(loader.MonoTag(n))
	}
	return strconv.Itoa(int(u.(*types.Basic).Kind()))
}

func tag(t types.Type) string { return strconv.Itoa(int(types.Unalias(t).(*types.Basic).Kind())) }

func fieldDataShape(prog *loader.Program, t types.Type) string {
	if isHandle(prog, t) {
		return "(.atom 50)"
	}
	return dataShape(prog, t)
}

func structDataShape(prog *loader.Program, x *types.Named) string {
	// A nominal tag is the first component. The remaining right spine
	// contains the fields in declaration order.
	st := x.Underlying().(*types.Struct)
	fields := fieldDataShape(prog, st.Field(st.NumFields()-1).Type())
	for i := st.NumFields() - 2; i >= 0; i-- {
		fields = "(.pair " + fieldDataShape(prog, st.Field(i).Type()) + " " + fields + ")"
	}
	return fmt.Sprintf("(.pair (.atom %d) %s)", loader.MonoTag(x), fields)
}

func dataShape(prog *loader.Program, t types.Type) string {
	if isEmptyStruct(t) {
		return "(.atom 98)"
	}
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
			return fmt.Sprintf("(.atom %d)", loader.MonoTag(x))
		}
		return structDataShape(prog, x)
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
	if isEmptyStruct(t) {
		return ".local", "(.atom 98)"
	}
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
		if n, ok := types.Unalias(x.Elem()).(*types.Named); ok {
			if _, isSt := n.Underlying().(*types.Struct); isSt {
				return ".cell", structDataShape(prog, n)
			}
		}
		return ".cell", dataShape(prog, x.Elem())
	case *types.Slice:
		return ".buffer", dataShape(prog, x.Elem())
	case *types.Array:
		return fmt.Sprintf("(.array %d)", x.Len()), dataShape(prog, x.Elem())
	case *types.Chan:
		return ".channel", fieldDataShape(prog, x.Elem())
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
		if sr, ok := structRole(prog, x); ok {
			switch sr {
			case Private:
				return ".cell", structDataShape(prog, x)
			case Channel:
				return ".channel", fmt.Sprintf("(.atom %d)", loader.MonoTag(x))
			default:
				return ".local", structDataShape(prog, x)
			}
		}
	}
	return ".local", dataShape(prog, t)
}

func registerType(prog *loader.Program, pos token.Pos, t types.Type, thread token.Pos) string {
	kind, elem := shape(prog, t)
	return fmt.Sprintf("⟨%d,%d,⟨%s,%s⟩⟩", thread, pos, kind, elem)
}

func zeroRegister(v types.Object) string {
	// The synthetic zero index register occupies a disjoint range (offset 2^62).
	return fmt.Sprintf("⟨0,%d,⟨.integer,(.atom 2)⟩⟩", uint64(v.Pos())+(1<<62))
}

func temporaryType(prog *loader.Program, t types.Type, pos token.Pos) string {
	kind, elem := shape(prog, t)
	// The fresh name occupies a disjoint range from declaration positions.
	return fmt.Sprintf("⟨0,%d,⟨%s,%s⟩⟩", uint64(pos)+(1<<63), kind, elem)
}

func (c *checker) reg(v types.Object) string {
	return registerType(c.prog, v.Pos(), c.objType(v), 0)
}

func (c *checker) temp(v types.Object, pos token.Pos) string {
	return temporaryType(c.prog, c.objType(v), pos)
}

func (c *checker) isPrivateRef(v types.Object) bool {
	return roleOf(c.prog, c.objType(v)) == Private
}

func (c *checker) fresh(v types.Object) {
	c.emit(".atom (.fresh " + c.reg(v) + ")")
	delete(c.moved, v)
	if c.isPrivateRef(v) {
		c.unique[v] = true
	} else {
		delete(c.unique, v)
	}
}

func (c *checker) bindParam(v types.Object) {
	c.fresh(v)
	if c.isPrivateRef(v) {
		c.emit(".atom (.alias " + c.reg(v) + " " + c.reg(v) + ")")
		delete(c.unique, v)
	}
}

func (c *checker) markNonUnique(v types.Object) {
	c.emit(".atom (.alias " + c.reg(v) + " " + c.reg(v) + ")")
	delete(c.unique, v)
}

func (c *checker) aliasTemp(v types.Object, pos token.Pos) {
	c.emit(".atom (.alias " + c.reg(v) + " " + c.temp(v, pos) + ")")
	delete(c.unique, v)
}

func (c *checker) aliasTo(src, dst types.Object) {
	c.emit(".atom (.alias " + c.reg(src) + " " + c.reg(dst) + ")")
	delete(c.unique, src)
	delete(c.unique, dst)
	delete(c.moved, dst)
}

func (c *checker) borrow(v types.Object) {
	c.emit(".atom (.borrow " + c.reg(v) + ")")
}

func (c *checker) recvMove(ch, dst types.Object) {
	c.emit(".atom (.recvMove " + c.reg(ch) + " " + c.reg(dst) + ")")
	delete(c.moved, dst)
	c.unique[dst] = true
}

func (c *checker) guardZero(v types.Object) {
	zr := zeroRegister(v)
	c.emit(".atom (.fresh " + zr + ")")
	c.emit(".atom (.guard " + zr + " " + c.reg(v) + ")")
}

func (c *checker) transfer(v types.Object, pos token.Pos) {
	c.emit(".atom (.alias " + c.reg(v) + " " + registerType(c.prog, v.Pos(), c.objType(v), pos) + ")")
	delete(c.unique, v)
}

func (c *checker) touch(v types.Object, mode string, path []bool, write bool) {
	bits := make([]string, len(path))
	for i, b := range path {
		bits[i] = strconv.FormatBool(b)
	}
	c.emit(fmt.Sprintf(".access %s %s [%s] %t", c.reg(v), mode, strings.Join(bits, ","), write))
}
