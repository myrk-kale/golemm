// Package check validates the closed Go subset and records its memory operations.
package check

import (
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
)

const Profile = "golemm/0.1"

type Source struct {
	Name   string
	SHA256 string
}

type Evidence struct {
	Profile   string
	Target    string
	Toolchain string
	Sources   []Source
	Functions []Function
	Calls     []Call
}

type Diagnostic struct {
	Position string
	Rule     string
	Reason   string
}

func (d Diagnostic) Error() string { return fmt.Sprintf("%s: %s: %s", d.Position, d.Rule, d.Reason) }

var (
	fileName   = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9]*\.go$`)
	identifier = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	decimal    = regexp.MustCompile(`^(0|[1-9][0-9]*)$`)
	toolchain  = regexp.MustCompile(`^go1\.26(\.[0-9]+)?$`)
)

type checker struct {
	fs      *token.FileSet
	info    *types.Info
	pkg     *types.Package
	sizes   types.Sizes
	result  Evidence
	facts   map[pair]bool
	locked  map[types.Object]bool
	block   *block
	visited map[ast.Node]bool
}

func (c *checker) reject(n ast.Node, rule, reason string) {
	panic(Diagnostic{c.fs.PositionFor(n.Pos(), false).String(), rule, reason})
}

// Only expected policy violations are converted to rejections. Every other
// panic propagates to the command boundary as an inconclusive analysis.
func Analyze(dir, target string) (out Evidence, err error) {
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
	if !toolchain.MatchString(runtime.Version()) {
		return out, fmt.Errorf("S01: build golemm with Go 1.26.x (got %s)", runtime.Version())
	}
	switch target {
	case "linux/amd64", "linux/arm64", "darwin/arm64":
	default:
		return out, fmt.Errorf("S01: unsupported target %q", target)
	}
	_, arch, _ := strings.Cut(target, "/")
	c := checker{visited: make(map[ast.Node]bool), fs: token.NewFileSet(), sizes: types.SizesFor("gc", arch),
		result: Evidence{Profile: Profile, Target: target, Toolchain: runtime.Version()},
		locked: make(map[types.Object]bool), info: &types.Info{
			Types: make(map[ast.Expr]types.TypeAndValue), Defs: make(map[*ast.Ident]types.Object),
			Uses: make(map[*ast.Ident]types.Object), Selections: make(map[*ast.SelectorExpr]*types.Selection),
		}}
	files, err := c.read(dir)
	if err != nil {
		return out, err
	}
	config := types.Config{GoVersion: "go1.26", Sizes: c.sizes}
	c.pkg, err = config.Check("main", c.fs, files, c.info)
	if err != nil {
		return out, Diagnostic{dir, "S03", err.Error()}
	}
	if _, ok := c.pkg.Scope().Lookup("main").(*types.Func); !ok {
		return out, Diagnostic{dir, "S02", "missing func main()"}
	}
	// Validate data layouts before building any proof term that expands a struct.
	for _, f := range files {
		for _, d := range f.Decls {
			if _, ok := d.(*ast.GenDecl); ok {
				c.decl(d)
			}
		}
	}
	for _, f := range files {
		for _, d := range f.Decls {
			if _, ok := d.(*ast.GenDecl); !ok {
				c.decl(d)
			}
		}
		c.coverage(f)
	}
	return c.result, nil
}

func (c *checker) read(dir string) ([]*ast.File, error) {
	root, err := os.Lstat(dir)
	if err != nil {
		return nil, err
	}
	if !root.IsDir() {
		return nil, Diagnostic{dir, "S02", "expected a directory without symlink indirection"}
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	var files []*ast.File
	for _, e := range entries {
		name := e.Name()
		if e.Type()&os.ModeSymlink != 0 {
			return nil, Diagnostic{name, "S02", "symbolic link in package"}
		}
		if e.IsDir() {
			continue
		}
		switch strings.ToLower(filepath.Ext(name)) {
		case ".go":
		case ".s", ".sx", ".o", ".a", ".syso", ".c", ".cc", ".cxx", ".cpp", ".h", ".hpp", ".hh", ".hxx", ".f", ".for", ".f90", ".m", ".swig", ".swigcxx":
			return nil, Diagnostic{name, "S02", "foreign code or object file"}
		default:
			continue
		}
		if !fileName.MatchString(name) || !e.Type().IsRegular() {
			return nil, Diagnostic{name, "S02", "expected a regular source named [A-Za-z][A-Za-z0-9]*.go"}
		}
		path := filepath.Join(dir, name)
		info, err := os.Lstat(path)
		if err != nil {
			return nil, err
		}
		if !info.Mode().IsRegular() {
			return nil, Diagnostic{name, "S02", "source is not regular"}
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		c.result.Sources = append(c.result.Sources, Source{name, fmt.Sprintf("%x", sha256.Sum256(data))})
		f, err := parser.ParseFile(c.fs, name, data, parser.ParseComments|parser.SkipObjectResolution|parser.AllErrors)
		if err != nil {
			return nil, Diagnostic{name, "S03", err.Error()}
		}
		if f.Name.Name != "main" || len(f.Imports) != 0 {
			c.reject(f, "S02", "only package main without imports is supported")
		}
		for _, group := range f.Comments {
			for _, cm := range group.List {
				s := cm.Text
				if s != "//" && (!strings.HasPrefix(s, "// ") || strings.HasPrefix(strings.TrimSpace(s[2:]), "+build") || strings.HasSuffix(strings.TrimSpace(s), "\\")) {
					c.reject(cm, "S02", "only ordinary // comments with a space are allowed")
				}
			}
		}
		files = append(files, f)
	}
	if len(files) == 0 {
		return nil, Diagnostic{dir, "S02", "no Go sources"}
	}
	return files, nil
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
		c.result.Functions = append(c.result.Functions, Function{Name: n.Name.Name, Plan: b.plan(), Signature: signature(c.info.Defs[n.Name].(*types.Func))})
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
	b, ok := t.(*types.Basic)
	return ok && b.Kind() >= types.Bool && b.Kind() <= types.Uint64 || ok && b.Kind() == types.String
}

func handle(t types.Type) bool {
	switch t.(type) {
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
		if ok && !obj.IsAlias() && (basic(t) || cat >= data && obj.Pkg() == c.pkg) {
			return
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
	c.reject(e, "S05", "type is outside the permitted data or handle grammar")
}
