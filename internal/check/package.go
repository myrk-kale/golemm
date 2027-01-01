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

const (
	Profile      = "golemm/0.5"
	maxMonoDepth = 16
)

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
	PackagePath        string `json:",omitempty"`
	BoundaryFileSHA256 string `json:",omitempty"`
	Sources            []Source
	Dependencies       []Dependency          `json:",omitempty"`
	VerifiedDeps       []loader.VerifiedDep  `json:",omitempty"`
	Exports            *loader.ModuleExports `json:",omitempty"`
	OpaqueTypes        []OpaqueType          `json:",omitempty"`
	Boundaries         []Boundary            `json:",omitempty"`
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

type genericDeclInfo struct {
	decl    *ast.FuncDecl
	fnObj   *types.Func
	pkg     *types.Package
	pkgPath string
	info    *types.Info
}

type monoItem struct {
	origFn  *types.Func
	targs   []types.Type
	typeEnv map[*types.TypeParam]types.Type
	sigID   int
	monoKey string
	depth   int
}

type capturedVar struct {
	obj types.Object
	pos token.Pos
}

type pendingClosure struct {
	lit       *ast.FuncLit
	captures  []capturedVar
	sigID     int
	name      string
	pkg       *types.Package
	pkgPath   string
	info      *types.Info
	typeEnv   map[*types.TypeParam]types.Type
	monoKey   string
	monoDepth int
}

type checker struct {
	prog            *loader.Program
	fs              *token.FileSet
	info            *types.Info
	pkg             *types.Package
	pkgPath         string
	sizes           types.Sizes
	result          Evidence
	facts           map[pair]bool
	nonEmpty        map[types.Object]bool
	nonNilErrs      map[types.Object]bool
	nonZero         map[types.Object]bool
	unique          map[types.Object]bool
	moved           map[types.Object]bool
	currentSig      *types.Signature
	currentBody     *ast.BlockStmt
	currentFunc     int
	pending         []pendingEntry
	inLoop          bool
	locked          map[types.Object]bool
	block           *block
	visited         map[ast.Node]bool
	usedBoundaries  map[loader.BoundaryKey]loader.Boundary
	usedOpaques     map[loader.OpaqueKey]loader.OpaqueType
	typeEnv         map[*types.TypeParam]types.Type
	monoKey         string
	monoDepth       int
	genericDecls    map[*types.Func]genericDeclInfo
	monoSeen        map[string]bool
	monoQueue       []monoItem
	pendingClosures []pendingClosure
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

func (c *checker) subst(t types.Type) types.Type {
	return loader.SubstType(t, c.typeEnv)
}

func (c *checker) typeOf(e ast.Expr) types.Type {
	return c.subst(c.info.TypeOf(e))
}

func (c *checker) objType(v types.Object) types.Type {
	if v == nil {
		return nil
	}
	return c.subst(v.Type())
}

func isGenericFuncDecl(n *ast.FuncDecl, fnObj *types.Func) bool {
	if n.Type.TypeParams != nil && len(n.Type.TypeParams.List) > 0 {
		return true
	}
	if fnObj != nil {
		if sig, ok := fnObj.Type().(*types.Signature); ok {
			if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
				return true
			}
		}
	}
	return false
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
		genericDecls:   make(map[*types.Func]genericDeclInfo),
		monoSeen:       make(map[string]bool),
		result: Evidence{
			Profile:            Profile,
			Target:             prog.Target,
			Toolchain:          prog.Toolchain,
			PackagePath:        prog.PackagePath,
			BoundaryFileSHA256: prog.BoundaryFileSHA256,
			Sources:            append([]Source(nil), prog.Sources...),
			Dependencies:       append([]Dependency(nil), prog.Dependencies...),
			VerifiedDeps:       append([]loader.VerifiedDep(nil), prog.VerifiedDeps...),
		},
	}

	// Pass 1: validate all package-level type and const declarations across internal packages
	// and index generic function/method declarations for monomorphization.
	for _, p := range prog.Packages {
		c.pkg = p.Types
		c.pkgPath = p.ImportPath
		c.info = p.Info
		c.visited = make(map[ast.Node]bool)
		for _, f := range p.Files {
			for _, d := range f.Decls {
				switch decl := d.(type) {
				case *ast.GenDecl:
					c.decl(decl)
				case *ast.FuncDecl:
					if decl.Body == nil || decl.Name.Name == "init" {
						c.reject(decl, "S07", "expected a function or method with a body, without init")
					}
					if fnObj, ok := p.Info.Defs[decl.Name].(*types.Func); ok && isGenericFuncDecl(decl, fnObj) {
						c.genericDecls[fnObj] = genericDeclInfo{
							decl:    decl,
							fnObj:   fnObj,
							pkg:     p.Types,
							pkgPath: p.ImportPath,
							info:    p.Info,
						}
					}
				}
			}
		}
	}

	// Pass 2: validate all non-generic function and method bodies and run independent AST coverage per package.
	for _, p := range prog.Packages {
		c.pkg = p.Types
		c.pkgPath = p.ImportPath
		c.info = p.Info
		c.typeEnv = nil
		c.monoKey = ""
		c.monoDepth = 0
		c.visited = make(map[ast.Node]bool)
		for _, f := range p.Files {
			for _, d := range f.Decls {
				if g, ok := d.(*ast.GenDecl); ok {
					c.markNodeVisited(g)
				}
			}
		}
		for _, f := range p.Files {
			for _, d := range f.Decls {
				if _, ok := d.(*ast.GenDecl); !ok {
					if fnDecl, ok := d.(*ast.FuncDecl); ok {
						if fnObj, ok := p.Info.Defs[fnDecl.Name].(*types.Func); ok && isGenericFuncDecl(fnDecl, fnObj) {
							c.markNodeVisited(fnDecl)
							continue
						}
					}
					c.decl(d)
					c.drainClosures()
				}
			}
			c.coverage(f)
		}
	}

	// Pass 3: monomorphize and verify every instantiated generic function or method in FIFO order.
	for len(c.monoQueue) > 0 {
		item := c.monoQueue[0]
		c.monoQueue = c.monoQueue[1:]
		gd, ok := c.genericDecls[item.origFn]
		if !ok {
			panic("missing generic declaration for " + item.origFn.FullName())
		}
		c.pkg = gd.pkg
		c.pkgPath = gd.pkgPath
		c.info = gd.info
		c.typeEnv = item.typeEnv
		c.monoKey = item.monoKey
		c.monoDepth = item.depth
		c.visited = make(map[ast.Node]bool)
		c.checkFuncDecl(gd.decl, gd.fnObj, item.sigID, item.targs)
		c.drainClosures()
	}

	c.finalizeBoundaries()
	c.finalizeExports(prog)
	return c.result, nil
}

func (c *checker) markNodeVisited(root ast.Node) {
	ast.Inspect(root, func(n ast.Node) bool {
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
				if z.Assign.IsValid() {
					c.reject(z, "S05", "type aliases are outside the subset")
				}
				isGeneric := z.TypeParams != nil && len(z.TypeParams.List) > 0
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
						if !isGeneric {
							c.typeExpr(a.Type, anyType)
						}
					}
				default:
					if isGeneric {
						c.reject(z, "S05", "generic types must be nonempty named structs")
					}
					if !basic(c.info.TypeOf(z.Type)) {
						c.reject(z, "S05", "only named data structs or defined basic types are allowed")
					}
					c.typeExpr(z.Type, base)
				}
				if !isGeneric && c.sizes.Sizeof(c.info.Defs[z.Name].Type()) <= 0 {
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
		if n.Body == nil || n.Name.Name == "init" {
			c.reject(n, "S07", "expected a function or method with a body, without init")
		}
		fnObj := c.info.Defs[n.Name].(*types.Func)
		c.checkFuncDecl(n, fnObj, int(fnObj.Pos()), nil)
	default:
		c.reject(d, "S03", "unsupported declaration")
	}
}

func (c *checker) checkFuncDecl(n *ast.FuncDecl, fnObj *types.Func, sigID int, targs []types.Type) {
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
	c.unique = make(map[types.Object]bool)
	c.moved = make(map[types.Object]bool)
	c.pending = nil
	c.inLoop = false
	c.currentFunc = len(c.result.Functions)
	c.currentBody = n.Body
	fnName := n.Name.Name
	var paramRoles []Role
	if n.Recv != nil {
		if len(n.Recv.List) != 1 || len(n.Recv.List[0].Names) != 1 {
			c.reject(n.Recv, "S07", "method receiver requires one explicit variable name")
		}
		recvField := n.Recv.List[0]
		recvID := recvField.Names[0]
		c.name(recvID)
		c.typeExpr(recvField.Type, anyType)
		recvObj := c.info.Defs[recvID]
		c.bindParam(recvObj)
		recvType := c.objType(recvObj)
		paramRoles = append(paramRoles, roleOf(c.prog, recvType))
		fnName = formatMethodName(recvType, n.Name.Name)
	} else if len(targs) > 0 {
		fnName = formatGenericName(fnName, targs)
	}
	for _, a := range n.Type.Params.List {
		if len(a.Names) == 0 {
			c.reject(a, "S07", "every parameter requires a name")
		}
		c.typeExpr(a.Type, anyType)
		for _, id := range a.Names {
			c.name(id)
			obj := c.info.Defs[id]
			c.bindParam(obj)
			paramRoles = append(paramRoles, roleOf(c.prog, c.objType(obj)))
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
	origSig := fnObj.Type().(*types.Signature)
	c.currentSig = c.subst(origSig).(*types.Signature)
	c.stmts(n.Body)
	c.result.Functions = append(c.result.Functions, Function{
		Package: c.pkgPath,
		Name:    fnName,
		Plan:    b.plan(),
		Signature: Signature{
			ID:         sigID,
			Parameters: paramRoles,
			Returns:    origSig.Results().Len() != 0,
		},
	})
}

func (c *checker) drainClosures() {
	for len(c.pendingClosures) > 0 {
		cl := c.pendingClosures[0]
		c.pendingClosures = c.pendingClosures[1:]
		prevPkg, prevPath, prevInfo := c.pkg, c.pkgPath, c.info
		prevEnv, prevKey, prevDepth := c.typeEnv, c.monoKey, c.monoDepth
		c.pkg = cl.pkg
		c.pkgPath = cl.pkgPath
		c.info = cl.info
		c.typeEnv = cl.typeEnv
		c.monoKey = cl.monoKey
		c.monoDepth = cl.monoDepth
		c.checkClosure(cl)
		c.pkg, c.pkgPath, c.info = prevPkg, prevPath, prevInfo
		c.typeEnv, c.monoKey, c.monoDepth = prevEnv, prevKey, prevDepth
	}
}

func (c *checker) checkClosure(cl pendingClosure) {
	var b block
	c.block = &b
	c.facts = make(map[pair]bool)
	c.nonEmpty = make(map[types.Object]bool)
	c.nonNilErrs = make(map[types.Object]bool)
	c.nonZero = make(map[types.Object]bool)
	c.unique = make(map[types.Object]bool)
	c.moved = make(map[types.Object]bool)
	c.pending = nil
	c.inLoop = false
	c.currentFunc = len(c.result.Functions)
	c.currentBody = cl.lit.Body

	var paramRoles []Role
	for _, capVar := range cl.captures {
		c.bindParam(capVar.obj)
		paramRoles = append(paramRoles, roleOf(c.prog, c.objType(capVar.obj)))
	}
	if cl.lit.Type.Params != nil {
		for _, a := range cl.lit.Type.Params.List {
			if len(a.Names) == 0 {
				c.reject(a, "S07", "every closure parameter requires a name")
			}
			c.typeExpr(a.Type, anyType)
			for _, id := range a.Names {
				c.name(id)
				obj := c.info.Defs[id]
				c.bindParam(obj)
				paramRoles = append(paramRoles, roleOf(c.prog, c.objType(obj)))
			}
		}
	}
	if r := cl.lit.Type.Results; r != nil {
		for _, field := range r.List {
			if len(field.Names) != 0 {
				c.reject(field, "S07", "named results are outside the subset")
			}
			c.typeExpr(field.Type, anyType)
		}
	}
	sig := c.typeOf(cl.lit).(*types.Signature)
	c.currentSig = sig
	c.stmts(cl.lit.Body)
	c.result.Functions = append(c.result.Functions, Function{
		Package: c.pkgPath,
		Name:    cl.name,
		Plan:    b.plan(),
		Signature: Signature{
			ID:         cl.sigID,
			Parameters: paramRoles,
			Returns:    sig.Results().Len() != 0,
		},
	})
}

func formatGenericName(name string, targs []types.Type) string {
	if len(targs) == 0 {
		return name
	}
	out := name + "["
	for i, ta := range targs {
		if i > 0 {
			out += ","
		}
		out += loader.TypeKey(ta)
	}
	return out + "]"
}

func formatMethodName(recvType types.Type, method string) string {
	u := types.Unalias(recvType)
	prefix := ""
	if p, ok := u.(*types.Pointer); ok {
		prefix = "*"
		u = types.Unalias(p.Elem())
	}
	if n, ok := u.(*types.Named); ok {
		name := n.Obj().Name()
		if targs := n.TypeArgs(); targs != nil && targs.Len() > 0 {
			list := make([]types.Type, targs.Len())
			for i := 0; i < targs.Len(); i++ {
				list[i] = targs.At(i)
			}
			name = formatGenericName(name, list)
		}
		return prefix + name + "." + method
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

func (c *checker) validateOpaqueTypeArgs(site ast.Node, t types.Type) {
	u := types.Unalias(t)
	if pt, ok := u.(*types.Pointer); ok {
		u = types.Unalias(pt.Elem())
	}
	named, ok := u.(*types.Named)
	if !ok {
		return
	}
	targs := named.TypeArgs()
	for i := 0; targs != nil && i < targs.Len(); i++ {
		ta := c.subst(targs.At(i))
		if loader.HasTypeParam(ta) || !c.isVerifiedType(ta) {
			c.reject(site, "S05", fmt.Sprintf("generic opaque type argument %s is outside the verified grammar", ta))
		}
		if ot, key, ok := c.prog.MatchOpaqueType(ta); ok {
			c.usedOpaques[key] = ot
		}
	}
}

func (c *checker) validateConcreteType(site ast.Node, t types.Type, cat category) {
	if t == nil || loader.HasTypeParam(t) {
		c.reject(site, "S05", "unresolved generic type parameter")
	}
	if isErrorType(t) {
		if cat >= data {
			return
		}
		c.reject(site, "S05", "error cannot be used as a map key or base constant")
	}
	if ot, key, ok := c.prog.MatchOpaqueType(t); ok {
		c.validateOpaqueTypeArgs(site, t)
		if ot.Mode == loader.OpaqueValue || cat == anyType {
			c.usedOpaques[key] = ot
			return
		}
		c.reject(site, "S05", fmt.Sprintf("opaque handle %s cannot be placed in a data field", t))
	}
	if isEmptyStruct(t) {
		if cat == anyType {
			return
		}
		c.reject(site, "S05", "empty struct is only allowed as a channel element")
	}
	if c.sizes.Sizeof(t) <= 0 {
		c.reject(site, "S05", "empty or unrepresentable type")
	}
	switch cat {
	case base:
		if !c.isMapKeyType(t) {
			c.reject(site, "S05", fmt.Sprintf("type %s is not a valid base or map key type", t))
		}
	case data:
		if !c.isVerifiedDataType(t) {
			c.reject(site, "S05", fmt.Sprintf("type %s is not a valid pure data type", t))
		}
	case anyType:
		if !c.isVerifiedType(t) {
			c.reject(site, "S05", fmt.Sprintf("type %s is outside the permitted data or handle grammar", t))
		}
	}
}

func (c *checker) typeExpr(e ast.Expr, cat category) {
	rawT := c.info.TypeOf(e)
	if rawT == nil {
		c.reject(e, "S03", "unresolved type")
	}
	t := c.subst(rawT)
	if loader.HasTypeParam(t) {
		c.reject(e, "S05", fmt.Sprintf("uninstantiated type parameter in %s", t))
	}
	if _, isTP := types.Unalias(rawT).(*types.TypeParam); isTP {
		c.markTypeVisited(e)
		c.validateConcreteType(e, t, cat)
		return
	}
	if isErrorType(t) {
		if cat >= data {
			return
		}
		c.reject(e, "S05", "error cannot be used as a map key or base constant")
	}
	if ot, key, ok := c.prog.MatchOpaqueType(t); ok {
		c.validateOpaqueTypeArgs(e, t)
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
	case *ast.IndexExpr:
		c.markTypeVisited(n)
		c.typeExpr(n.Index, anyType)
		c.validateConcreteType(n, t, cat)
		return
	case *ast.IndexListExpr:
		c.markTypeVisited(n)
		for _, idx := range n.Indices {
			c.typeExpr(idx, anyType)
		}
		c.validateConcreteType(n, t, cat)
		return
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
			elemT := c.typeOf(n.X)
			if sr, ok := structRole(c.prog, elemT); ok && sr == Private {
				c.typeExpr(n.X, anyType)
				return
			}
			c.typeExpr(n.X, data)
			return
		}
	case *ast.ChanType:
		if cat == anyType {
			elemT := c.typeOf(n.Value)
			if isEmptyStruct(elemT) {
				c.markTypeVisited(n.Value)
				return
			}
			if roleOf(c.prog, elemT) == Channel {
				c.reject(n.Value, "S05", "channels cannot carry channels or shared handles")
			}
			c.typeExpr(n.Value, anyType)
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

func (c *checker) finalizeExports(prog *loader.Program) {
	if prog.PackagePath == "" {
		return
	}
	var rootPkg *loader.Package
	for _, p := range prog.Packages {
		if p.Root {
			rootPkg = p
			break
		}
	}
	if rootPkg == nil || rootPkg.Name == "main" {
		return
	}
	pkgPath := prog.PackagePath
	exports := &loader.ModuleExports{}
	scope := rootPkg.Types.Scope()
	for _, name := range scope.Names() {
		obj := scope.Lookup(name)
		if !obj.Exported() {
			continue
		}
		switch o := obj.(type) {
		case *types.TypeName:
			if o.IsAlias() {
				continue
			}
			named, ok := o.Type().(*types.Named)
			if !ok || named.TypeParams().Len() > 0 {
				continue
			}
			r := roleOf(prog, named)
			var mode loader.OpaqueMode
			var recvMode loader.ArgMode
			switch r {
			case Value:
				mode = loader.OpaqueValue
				recvMode = loader.ArgData
			case Channel:
				mode = loader.OpaqueShared
				recvMode = loader.ArgShared
			default:
				mode = loader.OpaqueConfined
				recvMode = loader.ArgBorrow
			}
			exports.OpaqueTypes = append(exports.OpaqueTypes, loader.OpaqueType{
				Package: pkgPath,
				Name:    name,
				Pointer: false,
				Mode:    mode,
				Source:  "verified_cert",
			})
			ptrMode := loader.OpaqueConfined
			if r == Channel {
				ptrMode = loader.OpaqueShared
			}
			exports.OpaqueTypes = append(exports.OpaqueTypes, loader.OpaqueType{
				Package:     pkgPath,
				Name:        name,
				Pointer:     true,
				Mode:        ptrMode,
				Allocatable: r == Value,
				Source:      "verified_cert",
			})
			if st, ok := named.Underlying().(*types.Struct); ok {
				for i := 0; i < st.NumFields(); i++ {
					f := st.Field(i)
					if !f.Exported() {
						continue
					}
					fr := roleOf(prog, f.Type())
					var retMode loader.RetMode
					switch {
					case isErrorType(f.Type()):
						retMode = loader.RetError
					case fr == Value:
						retMode = loader.RetData
					case fr == Channel:
						if _, isChan := types.Unalias(f.Type()).(*types.Chan); isChan {
							retMode = loader.RetFreshChannel
						} else {
							retMode = loader.RetFreshShared
						}
					default:
						// Never expose mutable Role-1 handle fields across package boundaries.
						continue
					}
					sym := name + "." + f.Name()
					exports.OpaqueFields = append(exports.OpaqueFields, loader.OpaqueField{
						Package:  pkgPath,
						TypeName: name,
						Field:    f.Name(),
						Boundary: loader.Boundary{
							ID:      loader.BoundaryID(pkgPath, sym),
							Package: pkgPath,
							Symbol:  sym,
							Args:    []loader.ArgMode{recvMode},
							Returns: []loader.RetMode{retMode},
							Source:  "verified_cert",
						},
					})
				}
			}
			mset := types.NewMethodSet(types.NewPointer(named))
			for i := 0; i < mset.Len(); i++ {
				m, ok := mset.At(i).Obj().(*types.Func)
				if !ok || !m.Exported() {
					continue
				}
				sig, ok := m.Type().(*types.Signature)
				if !ok || sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
					continue
				}
				mRecvMode := recvMode
				if sig.Recv() != nil {
					if _, isPtr := sig.Recv().Type().(*types.Pointer); isPtr {
						if r == Channel {
							mRecvMode = loader.ArgShared
						} else {
							mRecvMode = loader.ArgBorrow
						}
					}
				}
				if b, ok := buildExportedBoundary(prog, pkgPath, name+"."+m.Name(), mRecvMode, sig); ok {
					exports.Contracts = append(exports.Contracts, b)
				}
			}
		case *types.Func:
			sig, ok := o.Type().(*types.Signature)
			if !ok || sig.TypeParams().Len() > 0 {
				continue
			}
			if b, ok := buildExportedBoundary(prog, pkgPath, name, "", sig); ok {
				exports.Contracts = append(exports.Contracts, b)
			}
		}
	}
	if len(exports.OpaqueTypes) > 0 || len(exports.OpaqueFields) > 0 || len(exports.Contracts) > 0 {
		c.result.Exports = exports
	}
}

func buildExportedBoundary(prog *loader.Program, pkgPath, sym string, recvMode loader.ArgMode, sig *types.Signature) (loader.Boundary, bool) {
	var args []loader.ArgMode
	allowSpawn := true
	if recvMode != "" {
		args = append(args, recvMode)
		if recvMode == loader.ArgBorrow || recvMode == loader.ArgRead || recvMode == loader.ArgMove {
			allowSpawn = false
		}
	}
	params := sig.Params()
	for i := 0; i < params.Len(); i++ {
		pt := params.At(i).Type()
		if sig.Variadic() && i == params.Len()-1 {
			if sl, ok := pt.(*types.Slice); ok {
				pt = sl.Elem()
			}
		}
		var mode loader.ArgMode
		if _, isFn := types.Unalias(pt).(*types.Signature); isFn {
			mode = loader.ArgCallback
			allowSpawn = false
		} else {
			switch roleOf(prog, pt) {
			case Value:
				mode = loader.ArgData
			case Private:
				mode = loader.ArgBorrow
				allowSpawn = false
			case Channel:
				if _, isChan := types.Unalias(pt).(*types.Chan); isChan {
					mode = loader.ArgChannel
				} else {
					mode = loader.ArgShared
				}
			default:
				return loader.Boundary{}, false
			}
		}
		args = append(args, mode)
	}
	results := sig.Results()
	hasErr := false
	handleCount := 0
	for i := 0; i < results.Len(); i++ {
		rt := results.At(i).Type()
		if isErrorType(rt) {
			hasErr = true
		} else if roleOf(prog, rt) != Value {
			handleCount++
		}
	}
	if hasErr && handleCount > 1 {
		return loader.Boundary{}, false
	}
	var rets []loader.RetMode
	for i := 0; i < results.Len(); i++ {
		rt := results.At(i).Type()
		switch {
		case isErrorType(rt):
			rets = append(rets, loader.RetError)
		case roleOf(prog, rt) == Value:
			rets = append(rets, loader.RetData)
		case roleOf(prog, rt) == Private:
			if hasErr {
				rets = append(rets, loader.RetFallibleHandle)
			} else {
				rets = append(rets, loader.RetFreshHandle)
			}
		case roleOf(prog, rt) == Channel:
			if _, isChan := types.Unalias(rt).(*types.Chan); isChan {
				if hasErr {
					rets = append(rets, loader.RetFallibleChannel)
				} else {
					rets = append(rets, loader.RetFreshChannel)
				}
			} else {
				if hasErr {
					rets = append(rets, loader.RetFallibleShared)
				} else {
					rets = append(rets, loader.RetFreshShared)
				}
			}
		default:
			return loader.Boundary{}, false
		}
	}
	return loader.Boundary{
		ID:         loader.BoundaryID(pkgPath, sym),
		Package:    pkgPath,
		Symbol:     sym,
		Args:       args,
		Variadic:   sig.Variadic(),
		Returns:    rets,
		AllowSpawn: allowSpawn,
		Source:     "verified_cert",
	}, true
}
