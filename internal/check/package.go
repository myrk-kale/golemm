// Package check validates the Go subset and trust boundaries and records memory operations.
package check

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"regexp"

	"github.com/myrk-kale/golemm/internal/loader"
)

const Profile = "golemm/0.4"

type Source = loader.Source
type Dependency = loader.Dependency
type Boundary = loader.Boundary
type OpaqueType = loader.OpaqueType
type Options = loader.Options
type Diagnostic = loader.Diagnostic

type Evidence struct {
	Profile            string
	Target             string
	Toolchain          string
	BoundaryFileSHA256 string `json:",omitempty"`
	Sources            []Source
	Dependencies       []Dependency `json:",omitempty"`
	OpaqueTypes        []OpaqueType `json:",omitempty"`
	Boundaries         []Boundary   `json:",omitempty"`
	Functions          []Function
	Calls              []Call
	ExternalCalls      []ExternalCall `json:",omitempty"`
}

var (
	identifier = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
)

type pendingEntry struct {
	err    types.Object
	handle types.Object
}

type checker struct {
	prog           *loader.Program
	fs             *token.FileSet
	info           *types.Info
	pkg            *types.Package
	pkgPath        string
	sizes          types.Sizes
	result         Evidence
	facts          map[pair]bool
	nonEmpty       map[types.Object]bool
	nonNilErrs     map[types.Object]bool
	nonZero        map[types.Object]bool
	currentSig     *types.Signature
	currentFunc    int
	pending        []pendingEntry
	inLoop         bool
	locked         map[types.Object]bool
	block          *block
	visited        map[ast.Node]bool
	usedBoundaries map[loader.BoundaryKey]loader.Boundary
	usedOpaques    map[loader.OpaqueKey]loader.OpaqueType
}

func (c *checker) reject(n ast.Node, rule, reason string) {
	panic(Diagnostic{Position: c.fs.PositionFor(n.Pos(), false).String(), Rule: rule, Reason: reason})
}

func (c *checker) isInternalPkg(pkg *types.Package) bool {
	if pkg == nil {
		return false
	}
	_, ok := c.prog.InternalByPkg[pkg]
	return ok
}

func Analyze(dir, target string) (Evidence, error) {
	return AnalyzeWithOptions(dir, target, Options{})
}

func AnalyzeWithOptions(dir, target string, opts Options) (Evidence, error) {
	prog, err := loader.Load(dir, target, opts)
	if err != nil {
		return Evidence{}, err
	}
	return AnalyzeProgram(prog)
}

// Only expected policy violations are converted to rejections. Every other
// panic propagates to the command boundary as an inconclusive analysis.
func AnalyzeProgram(prog *loader.Program) (out Evidence, err error) {
	defer func() {
		if v := recover(); v != nil {
			if d, ok := v.(Diagnostic); ok {
				out = Evidence{}
				err = d
				return
			}
			panic(v)
		}
	}()
	c := checker{
		prog:           prog,
		fs:             prog.FileSet,
		sizes:          prog.Sizes,
		locked:         make(map[types.Object]bool),
		usedBoundaries: make(map[loader.BoundaryKey]loader.Boundary),
		usedOpaques:    make(map[loader.OpaqueKey]loader.OpaqueType),
		result: Evidence{
			Profile:            Profile,
			Target:             prog.Target,
			Toolchain:          prog.Toolchain,
			BoundaryFileSHA256: prog.BoundaryFileSHA256,
			Sources:            append([]Source(nil), prog.Sources...),
			Dependencies:       append([]Dependency(nil), prog.Dependencies...),
		},
	}

	// Pass 1: validate all package-level type and const declarations across internal packages
	// before building proof terms that expand structs.
	for _, p := range prog.Packages {
		c.pkg = p.Types
		c.pkgPath = p.ImportPath
		c.info = p.Info
		c.visited = make(map[ast.Node]bool)
		for _, f := range p.Files {
			for _, d := range f.Decls {
				if _, ok := d.(*ast.GenDecl); ok {
					c.decl(d)
				}
			}
		}
	}

	// Pass 2: validate all function and method bodies and run independent AST coverage per package.
	for _, p := range prog.Packages {
		c.pkg = p.Types
		c.pkgPath = p.ImportPath
		c.info = p.Info
		c.visited = make(map[ast.Node]bool)
		for _, f := range p.Files {
			for _, d := range f.Decls {
				if g, ok := d.(*ast.GenDecl); ok {
					c.markGenDeclVisited(g)
				}
			}
		}
		for _, f := range p.Files {
			for _, d := range f.Decls {
				if _, ok := d.(*ast.GenDecl); !ok {
					c.decl(d)
				}
			}
			c.coverage(f)
		}
	}

	c.finalizeBoundaries()
	return c.result, nil
}

func (c *checker) markGenDeclVisited(g *ast.GenDecl) {
	ast.Inspect(g, func(n ast.Node) bool {
		if n != nil {
			c.visited[n] = true
		}
		return true
	})
}

func (c *checker) name(id *ast.Ident) {
	obj := c.info.Defs[id]
	if !identifier.MatchString(id.Name) || obj == nil || types.Universe.Lookup(id.Name) != nil {
		c.reject(id, "S04", "invalid, blank or predeclared name")
	}
	if obj.Parent() != nil && obj.Parent() != c.pkg.Scope() {
		if _, outer := obj.Parent().Parent().LookupParent(id.Name, id.Pos()); outer != nil {
			c.reject(id, "S04", "declaration shadows "+id.Name)
		}
	}
}

func un(e ast.Expr) ast.Expr { return ast.Unparen(e) }

func (c *checker) decl(d ast.Decl) {
	switch n := d.(type) {
	case *ast.GenDecl:
		if n.Tok == token.IMPORT {
			return
		}
		if n.Tok != token.TYPE && n.Tok != token.CONST {
			c.reject(n, "S02", "package variables are forbidden")
		}
		for _, spec := range n.Specs {
			switch z := spec.(type) {
			case *ast.TypeSpec:
				c.name(z.Name)
				if z.Assign.IsValid() || z.TypeParams != nil {
					c.reject(z, "S05", "type aliases and generic types are outside the subset")
				}
				switch underlying := un(z.Type).(type) {
				case *ast.StructType:
					if len(underlying.Fields.List) == 0 {
						c.reject(z, "S05", "only nonempty, named data structs are allowed")
					}
					for _, a := range underlying.Fields.List {
						if len(a.Names) == 0 {
							c.reject(a, "S05", "embedded struct fields are outside the subset")
						}
						for _, fname := range a.Names {
							c.name(fname)
						}
						c.typeExpr(a.Type, anyType)
					}
				default:
					if !basic(c.info.TypeOf(z.Type)) {
						c.reject(z, "S05", "only named data structs or defined basic types are allowed")
					}
					c.typeExpr(z.Type, base)
				}
				if c.sizes.Sizeof(c.info.Defs[z.Name].Type()) <= 0 {
					c.reject(z, "S05", "unrepresentable type size")
				}
			case *ast.ValueSpec:
				if len(z.Names) == 0 {
					c.reject(z, "S07", "expected const name")
				}
				if z.Type != nil {
					c.typeExpr(z.Type, base)
				}
				for _, id := range z.Names {
					c.name(id)
					if !c.isMapKeyType(c.info.Defs[id].Type()) && !isUntypedBasic(c.info.Defs[id].Type()) {
						c.reject(id, "S05", "constant must have a base data type")
					}
				}
				for _, val := range z.Values {
					c.expr(val)
				}
			default:
				c.reject(n, "S02", "unexpected package declaration")
			}
		}
	case *ast.FuncDecl:
		if n.Body == nil || n.Type.TypeParams != nil || n.Name.Name == "init" {
			c.reject(n, "S07", "expected a non-generic function or method with a body, without init")
		}
		if n.Recv == nil {
			c.name(n.Name)
		} else {
			if !identifier.MatchString(n.Name.Name) {
				c.reject(n.Name, "S04", "invalid method name")
			}
		}
		var b block
		c.block = &b
		c.facts = make(map[pair]bool)
		c.nonEmpty = make(map[types.Object]bool)
		c.nonNilErrs = make(map[types.Object]bool)
		c.nonZero = make(map[types.Object]bool)
		c.pending = nil
		c.inLoop = false
		c.currentFunc = len(c.result.Functions)
		fnName := n.Name.Name
		if n.Recv != nil {
			if len(n.Recv.List) != 1 || len(n.Recv.List[0].Names) != 1 {
				c.reject(n.Recv, "S07", "method receiver requires one explicit variable name")
			}
			recvField := n.Recv.List[0]
			recvID := recvField.Names[0]
			c.name(recvID)
			c.typeExpr(recvField.Type, anyType)
			recvObj := c.info.Defs[recvID]
			c.fresh(recvObj)
			fnName = formatMethodName(recvObj.Type(), n.Name.Name)
		}
		for _, a := range n.Type.Params.List {
			if len(a.Names) == 0 {
				c.reject(a, "S07", "every parameter requires a name")
			}
			c.typeExpr(a.Type, anyType)
			for _, id := range a.Names {
				c.name(id)
				c.fresh(c.info.Defs[id])
			}
		}
		if r := n.Type.Results; r != nil {
			for _, field := range r.List {
				if len(field.Names) != 0 {
					c.reject(field, "S07", "named results are outside the subset")
				}
				c.typeExpr(field.Type, anyType)
			}
		}
		fnObj := c.info.Defs[n.Name].(*types.Func)
		c.currentSig = fnObj.Type().(*types.Signature)
		c.stmts(n.Body)
		c.result.Functions = append(c.result.Functions, Function{
			Package:   c.pkgPath,
			Name:      fnName,
			Plan:      b.plan(),
			Signature: signatureOf(c.prog, fnObj),
		})
	default:
		c.reject(d, "S03", "unsupported declaration")
	}
}

func formatMethodName(recvType types.Type, method string) string {
	u := types.Unalias(recvType)
	prefix := ""
	if p, ok := u.(*types.Pointer); ok {
		prefix = "*"
		u = types.Unalias(p.Elem())
	}
	if n, ok := u.(*types.Named); ok {
		return prefix + n.Obj().Name() + "." + method
	}
	return method
}

type category int

const (
	base category = iota
	data
	anyType
)

func basic(t types.Type) bool {
	b, ok := types.Unalias(t).(*types.Basic)
	if !ok {
		return false
	}
	k := b.Kind()
	return (k >= types.Bool && k <= types.Uint64) || k == types.Float32 || k == types.Float64 || k == types.String
}

func isUntypedBasic(t types.Type) bool {
	b, ok := types.Unalias(t).(*types.Basic)
	if !ok {
		return false
	}
	k := b.Kind()
	return k == types.UntypedBool || k == types.UntypedInt || k == types.UntypedRune ||
		k == types.UntypedFloat || k == types.UntypedString
}

func isFloatType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	k := b.Kind()
	return k == types.Float32 || k == types.Float64 || k == types.UntypedFloat
}

func isUnsignedType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	k := b.Kind()
	return k >= types.Uint && k <= types.Uint64
}

func isIntegerType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	k := b.Kind()
	return (k >= types.Int && k <= types.Uint64) || k == types.UntypedInt || k == types.UntypedRune
}

func (c *checker) isMapKeyType(t types.Type) bool {
	if t == nil {
		return false
	}
	if ot, _, ok := c.prog.MatchOpaqueType(t); ok {
		return ot.Mode == loader.OpaqueValue
	}
	u := types.Unalias(t)
	if basic(u) {
		return true
	}
	if n, ok := u.(*types.Named); ok && c.isInternalPkg(n.Obj().Pkg()) && basic(n.Underlying()) {
		return true
	}
	return false
}

func isHandle(prog *loader.Program, t types.Type) bool {
	if t == nil || isErrorType(t) {
		return false
	}
	r := roleOf(prog, t)
	return r == Private || r == Channel
}

func (c *checker) handle(t types.Type) bool {
	return isHandle(c.prog, t)
}

func (c *checker) size(e ast.Expr, positive bool) int64 {
	v := c.info.Types[un(e)].Value
	if v == nil || v.Kind() != constant.Int {
		c.reject(e, "S05", "size must be an integer constant")
	}
	n, exact := constant.Int64Val(v)
	if !exact || n < 0 || (positive && n == 0) || constant.BitLen(v) > 31 {
		c.reject(e, "S05", "size outside the allowed range")
	}
	return n
}

func (c *checker) typeExpr(e ast.Expr, cat category) {
	t := c.info.TypeOf(e)
	if t == nil {
		c.reject(e, "S03", "unresolved type")
	}
	if isErrorType(t) {
		if cat >= data {
			return
		}
		c.reject(e, "S05", "error cannot be used as a map key or base constant")
	}
	if ot, key, ok := c.prog.MatchOpaqueType(t); ok {
		c.markTypeVisited(e)
		if ot.Mode == loader.OpaqueValue || cat == anyType {
			c.usedOpaques[key] = ot
			return
		}
		c.reject(e, "S05", fmt.Sprintf("opaque handle %s cannot be placed in a data field", t))
	}
	if c.sizes.Sizeof(t) <= 0 {
		c.reject(e, "S05", "empty or unrepresentable type")
	}
	switch n := un(e).(type) {
	case *ast.Ident:
		obj, ok := c.info.Uses[n].(*types.TypeName)
		if !ok {
			break
		}
		if obj.IsAlias() && obj.Name() != "byte" && obj.Name() != "rune" {
			break
		}
		if basic(t) {
			return
		}
		if c.isInternalPkg(obj.Pkg()) {
			if basic(t.Underlying()) {
				return
			}
			if sr, ok := structRole(c.prog, t); ok {
				if cat == anyType || (cat == data && sr == Value) {
					return
				}
			}
		}
	case *ast.SelectorExpr:
		c.visited[n] = true
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				if obj, ok := c.info.Uses[n.Sel].(*types.TypeName); ok && !obj.IsAlias() && c.isInternalPkg(obj.Pkg()) {
					if basic(t.Underlying()) {
						return
					}
					if sr, ok := structRole(c.prog, t); ok {
						if cat == anyType || (cat == data && sr == Value) {
							return
						}
					}
				}
			}
		}
	case *ast.ArrayType:
		if n.Len != nil && cat >= data {
			c.size(n.Len, true)
			c.typeExpr(n.Elt, data)
			return
		}
		if n.Len == nil && cat == anyType {
			c.typeExpr(n.Elt, data)
			return
		}
	case *ast.StarExpr:
		if cat == anyType {
			elemT := c.info.TypeOf(n.X)
			if sr, ok := structRole(c.prog, elemT); ok && sr == Private {
				c.typeExpr(n.X, anyType)
				return
			}
			c.typeExpr(n.X, data)
			return
		}
	case *ast.ChanType:
		if cat == anyType {
			if isEmptyStruct(c.info.TypeOf(n.Value)) {
				c.markTypeVisited(n.Value)
				return
			}
			c.typeExpr(n.Value, data)
			return
		}
	case *ast.MapType:
		if cat == anyType {
			c.typeExpr(n.Key, base)
			c.typeExpr(n.Value, data)
			return
		}
	}
	c.reject(e, "S05", fmt.Sprintf("type %s is outside the permitted data or handle grammar", t))
}

func (c *checker) markTypeVisited(e ast.Expr) {
	ast.Inspect(e, func(n ast.Node) bool {
		if n != nil {
			c.visited[n] = true
		}
		return true
	})
}
