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

const Profile = "golemm/0.2"

type Source = loader.Source
type Dependency = loader.Dependency
type Boundary = loader.Boundary
type Options = loader.Options
type Diagnostic = loader.Diagnostic

type Evidence struct {
	Profile            string
	Target             string
	Toolchain          string
	BoundaryFileSHA256 string `json:",omitempty"`
	Sources            []Source
	Dependencies       []Dependency `json:",omitempty"`
	Boundaries         []Boundary   `json:",omitempty"`
	Functions          []Function
	Calls              []Call
	ExternalCalls      []ExternalCall `json:",omitempty"`
}

var (
	identifier = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	decimal    = regexp.MustCompile(`^(0|[1-9][0-9]*)$`)
)

type checker struct {
	prog           *loader.Program
	fs             *token.FileSet
	info           *types.Info
	pkg            *types.Package
	pkgPath        string
	sizes          types.Sizes
	result         Evidence
	facts          map[pair]bool
	locked         map[types.Object]bool
	block          *block
	visited        map[ast.Node]bool
	usedBoundaries map[loader.BoundaryKey]loader.Boundary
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

	// Pass 2: validate all function bodies and run independent AST coverage per package.
	for _, p := range prog.Packages {
		c.pkg = p.Types
		c.pkgPath = p.ImportPath
		c.info = p.Info
		c.visited = make(map[ast.Node]bool)
		// Mark GenDecl selector expressions (such as imported type names or consts) visited.
		for _, f := range p.Files {
			for _, d := range f.Decls {
				if _, ok := d.(*ast.GenDecl); ok {
					c.markGenDeclVisited(d.(*ast.GenDecl))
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
			// Imports are validated in loader.Load (no unsafe/C, no blank/dot imports).
			return
		}
		if len(n.Specs) != 1 || n.Lparen.IsValid() {
			c.reject(n, "S07", "one declaration per statement")
		}
		switch z := n.Specs[0].(type) {
		case *ast.TypeSpec:
			c.name(z.Name)
			st, ok := un(z.Type).(*ast.StructType)
			if !ok || z.Assign.IsValid() || z.TypeParams != nil || len(st.Fields.List) == 0 {
				c.reject(z, "S05", "only nonempty, named data structs are allowed")
			}
			for _, a := range st.Fields.List {
				if len(a.Names) != 1 || a.Tag != nil {
					c.reject(a, "S05", "expected one explicit field without tags")
				}
				c.name(a.Names[0])
				c.typeExpr(a.Type, data)
			}
			if c.sizes.Sizeof(c.info.Defs[z.Name].Type()) <= 0 {
				c.reject(z, "S05", "unrepresentable struct size")
			}
		case *ast.ValueSpec:
			if n.Tok != token.CONST {
				c.reject(n, "S02", "package variables are forbidden")
			}
			if len(z.Names) != 1 || z.Type == nil || len(z.Values) != 1 {
				c.reject(n, "S07", "expected const name B = expression")
			}
			c.name(z.Names[0])
			c.typeExpr(z.Type, base)
			c.expr(z.Values[0])
		default:
			c.reject(n, "S02", "unexpected package declaration")
		}
	case *ast.FuncDecl:
		if n.Recv != nil || n.Body == nil || n.Type.TypeParams != nil || n.Name.Name == "init" {
			c.reject(n, "S07", "expected a non-generic function with a body, without init or a receiver")
		}
		c.name(n.Name)
		var b block
		c.block = &b
		c.facts = make(map[pair]bool)
		for _, a := range n.Type.Params.List {
			if len(a.Names) != 1 {
				c.reject(a, "S07", "one name per parameter")
			}
			c.name(a.Names[0])
			c.typeExpr(a.Type, anyType)
			c.fresh(c.info.Defs[a.Names[0]])
		}
		if r := n.Type.Results; r != nil {
			if len(r.List) != 1 || len(r.List[0].Names) != 0 {
				c.reject(r, "S07", "expected a single unnamed result")
			}
			c.typeExpr(r.List[0].Type, anyType)
		}
		c.stmts(n.Body)
		c.result.Functions = append(c.result.Functions, Function{
			Package:   c.pkgPath,
			Name:      n.Name.Name,
			Plan:      b.plan(),
			Signature: signature(c.info.Defs[n.Name].(*types.Func)),
		})
	default:
		c.reject(d, "S03", "unsupported declaration")
	}
}

type category int

const (
	base category = iota
	data
	anyType
)

func basic(t types.Type) bool {
	b, ok := types.Unalias(t).(*types.Basic)
	return ok && b.Kind() >= types.Bool && b.Kind() <= types.Uint64 || ok && b.Kind() == types.String
}

func handle(t types.Type) bool {
	switch types.Unalias(t).(type) {
	case *types.Slice, *types.Map, *types.Pointer, *types.Chan:
		return true
	}
	return false
}

func (c *checker) size(e ast.Expr, positive bool) {
	lit, ok := un(e).(*ast.BasicLit)
	if !ok || lit.Kind != token.INT || !decimal.MatchString(lit.Value) {
		c.reject(e, "S05", "size must be a decimal literal")
	}
	v := c.info.Types[un(e)].Value
	if v == nil || constant.Sign(v) < 0 || positive && constant.Sign(v) == 0 || constant.BitLen(v) > 31 {
		c.reject(e, "S05", "size outside the allowed range")
	}
}

func (c *checker) typeExpr(e ast.Expr, cat category) {
	t := c.info.TypeOf(e)
	if t == nil {
		c.reject(e, "S03", "unresolved type")
	}
	if c.sizes.Sizeof(t) <= 0 {
		c.reject(e, "S05", "empty or unrepresentable type")
	}
	switch n := un(e).(type) {
	case *ast.Ident:
		obj, ok := c.info.Uses[n].(*types.TypeName)
		if ok && !obj.IsAlias() && (basic(t) || cat >= data && c.isInternalPkg(obj.Pkg())) {
			return
		}
	case *ast.SelectorExpr:
		c.visited[n] = true
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := c.info.Uses[pkgID].(*types.PkgName); ok {
				if obj, ok := c.info.Uses[n.Sel].(*types.TypeName); ok && !obj.IsAlias() && cat >= data && c.isInternalPkg(obj.Pkg()) {
					return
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
			c.typeExpr(n.X, data)
			return
		}
	case *ast.ChanType:
		if n.Dir == ast.SEND|ast.RECV && cat == anyType {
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
