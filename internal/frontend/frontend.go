// Package frontend performs a purely syntactic transliteration of a loaded Go
// program into a Golemm.Frontend.SProg Lean term, independently of internal/check.
// It performs no flow analysis, bounds tracking, or effect-plan lowering: Lean
// executes its formally verified front-end checker and lowerer on this AST.
package frontend

import (
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"sort"
	"strconv"
	"strings"

	"github.com/myrk-kale/golemm/internal/loader"
)

type Artifact struct {
	LeanSProg string
	SHA256    string
}

type serializer struct {
	prog           *loader.Program
	info           *types.Info
	pkg            *types.Package
	visited        map[ast.Node]bool
	usedBoundaries map[loader.BoundaryKey]loader.Boundary
}

type fail struct {
	err error
}

func (s *serializer) abort(n ast.Node, reason string) {
	pos := s.prog.FileSet.PositionFor(n.Pos(), false).String()
	panic(fail{loader.Diagnostic{Position: pos, Rule: "S19", Reason: "frontend extraction: " + reason}})
}

func (s *serializer) isInternalPkg(pkg *types.Package) bool {
	if pkg == nil {
		return false
	}
	_, ok := s.prog.InternalByPkg[pkg]
	return ok
}

func Build(prog *loader.Program) (out Artifact, err error) {
	defer func() {
		if v := recover(); v != nil {
			if f, ok := v.(fail); ok {
				out = Artifact{}
				err = f.err
				return
			}
			panic(v)
		}
	}()
	s := serializer{
		prog:           prog,
		usedBoundaries: make(map[loader.BoundaryKey]loader.Boundary),
	}
	var funcs []string
	for _, p := range prog.Packages {
		s.pkg = p.Types
		s.info = p.Info
		s.visited = make(map[ast.Node]bool)
		for _, f := range p.Files {
			for _, d := range f.Decls {
				switch decl := d.(type) {
				case *ast.GenDecl:
					ast.Inspect(decl, func(n ast.Node) bool {
						if n != nil {
							s.visited[n] = true
						}
						return true
					})
				case *ast.FuncDecl:
					funcs = append(funcs, s.encodeFunc(decl))
				default:
					s.abort(d, "unsupported top-level declaration")
				}
			}
			s.verifyCoverage(f)
		}
	}
	boundaries := s.encodeBoundaries()
	lean := fmt.Sprintf("⟨[%s],[%s]⟩", strings.Join(funcs, ","), strings.Join(boundaries, ","))
	return Artifact{
		LeanSProg: lean,
		SHA256:    fmt.Sprintf("%x", sha256.Sum256([]byte(lean))),
	}, nil
}

func (s *serializer) verifyCoverage(f *ast.File) {
	ast.Inspect(f, func(n ast.Node) bool {
		if s.visited[n] {
			return true
		}
		switch x := n.(type) {
		case *ast.BlockStmt:
			return true
		case *ast.StarExpr:
			if s.info.Types[x].IsType() {
				return true
			}
		case *ast.UnaryExpr:
			if x.Op != token.ARROW {
				return true
			}
		case *ast.SelectorExpr:
			if s.info.Types[x].IsType() {
				return true
			}
		case ast.Stmt, *ast.CallExpr, *ast.IndexExpr:
		default:
			return true
		}
		s.abort(n, "unaccounted AST node in independent frontend serializer")
		return false
	})
}

func un(e ast.Expr) ast.Expr { return ast.Unparen(e) }

func basic(t types.Type) bool {
	b, ok := types.Unalias(t).(*types.Basic)
	return ok && b.Kind() >= types.Bool && b.Kind() <= types.Uint64 || ok && b.Kind() == types.String
}

func isAnyInterface(t types.Type) bool {
	iface, ok := types.Unalias(t).(*types.Interface)
	return ok && iface.NumMethods() == 0 && iface.IsMethodSet()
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
		st := x.Underlying().(*types.Struct)
		fields := dataShape(st.Field(st.NumFields() - 1).Type())
		for i := st.NumFields() - 2; i >= 0; i-- {
			fields = "(.pair " + dataShape(st.Field(i).Type()) + " " + fields + ")"
		}
		return fmt.Sprintf("(.pair (.atom %d) %s)", 100+int(x.Obj().Pos()), fields)
	default:
		panic("unsupported data shape in frontend")
	}
}

func fieldPath(st *types.Struct, index int) []bool {
	out := []bool{true}
	for j := 0; j < index; j++ {
		out = append(out, true)
	}
	if index+1 < st.NumFields() {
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

func encodeReg(v types.Object) string {
	kind, elem := shape(v.Type())
	return fmt.Sprintf("⟨0,%d,⟨%s,%s⟩⟩", v.Pos(), kind, dataShape(elem))
}

func encodePath(path []bool) string {
	bits := make([]string, len(path))
	for i, b := range path {
		bits[i] = strconv.FormatBool(b)
	}
	return "[" + strings.Join(bits, ",") + "]"
}

func typeRole(t types.Type) int {
	switch types.Unalias(t).(type) {
	case *types.Chan:
		return 2
	case *types.Pointer, *types.Slice, *types.Map:
		return 1
	default:
		return 0
	}
}

func encodeSignature(fn *types.Func) string {
	sig := fn.Type().(*types.Signature)
	args := make([]string, sig.Params().Len())
	for i := 0; i < sig.Params().Len(); i++ {
		args[i] = strconv.Itoa(typeRole(sig.Params().At(i).Type()))
	}
	return fmt.Sprintf("⟨%d,[%s],%t⟩", fn.Pos(), strings.Join(args, ","), sig.Results().Len() != 0)
}

func encodeStmtSeq(stmts []string) string {
	out := ".nil"
	for i := len(stmts) - 1; i >= 0; i-- {
		out = fmt.Sprintf("(.cons %s %s)", stmts[i], out)
	}
	return out
}

func (s *serializer) encodeFunc(n *ast.FuncDecl) string {
	fn := s.info.Defs[n.Name].(*types.Func)
	var params []string
	for _, field := range n.Type.Params.List {
		for _, id := range field.Names {
			params = append(params, encodeReg(s.info.Defs[id]))
		}
	}
	body := encodeStmtSeq(s.encodeStmts(n.Body))
	return fmt.Sprintf("⟨%s,[%s],%s⟩", encodeSignature(fn), strings.Join(params, ","), body)
}

func (s *serializer) encodeStmts(body *ast.BlockStmt) []string {
	out := make([]string, 0, len(body.List))
	for _, st := range body.List {
		out = append(out, s.encodeStmt(st))
	}
	return out
}

func (s *serializer) variable(e ast.Expr) types.Object {
	id, ok := un(e).(*ast.Ident)
	if !ok {
		s.abort(e, "expected variable identifier")
	}
	v, ok := s.info.ObjectOf(id).(*types.Var)
	if !ok || v.IsField() {
		s.abort(e, "expected local or parameter variable")
	}
	return v
}

func (s *serializer) builtinName(call *ast.CallExpr) string {
	if id, ok := un(call.Fun).(*ast.Ident); ok {
		if b, ok := s.info.Uses[id].(*types.Builtin); ok {
			return b.Name()
		}
	}
	return ""
}

func (s *serializer) encodeStmt(st ast.Stmt) string {
	s.visited[st] = true
	switch n := st.(type) {
	case *ast.BlockStmt:
		return fmt.Sprintf("(.block %s)", encodeStmtSeq(s.encodeStmts(n)))
	case *ast.DeclStmt:
		decl, ok := n.Decl.(*ast.GenDecl)
		if !ok || len(decl.Specs) != 1 {
			s.abort(n, "expected single var declaration")
		}
		vs := decl.Specs[0].(*ast.ValueSpec)
		dst := s.info.Defs[vs.Names[0]]
		if len(vs.Values) == 0 {
			return fmt.Sprintf("(.varZero %s)", encodeReg(dst))
		}
		return fmt.Sprintf("(.varInit %s %s)", encodeReg(dst), s.encodeRhs(vs.Values[0]))
	case *ast.AssignStmt:
		if id, ok := un(n.Lhs[0]).(*ast.Ident); ok {
			dst := s.info.ObjectOf(id)
			return fmt.Sprintf("(.assignVar %s %s)", encodeReg(dst), s.encodeRhs(n.Rhs[0]))
		}
		rhs := s.encodeExpr(n.Rhs[0])
		lhs := s.encodeLVal(n.Lhs[0], nil)
		return fmt.Sprintf("(.assignLVal %s %s)", lhs, rhs)
	case *ast.IncDecStmt:
		dst := s.variable(n.X)
		return fmt.Sprintf("(.incDec %s)", encodeReg(dst))
	case *ast.ExprStmt:
		call, ok := un(n.X).(*ast.CallExpr)
		if !ok {
			s.abort(n, "expected call statement")
		}
		return s.encodeCallStmt(call, false)
	case *ast.GoStmt:
		return s.encodeCallStmt(n.Call, true)
	case *ast.SendStmt:
		ch := s.variable(n.Chan)
		val := s.encodeExpr(n.Value)
		return fmt.Sprintf("(.send %s %s)", encodeReg(ch), val)
	case *ast.ReturnStmt:
		if len(n.Results) == 0 {
			return "(.ret none)"
		}
		return fmt.Sprintf("(.ret (some %s))", s.encodeExpr(n.Results[0]))
	case *ast.IfStmt:
		cond := s.encodeExpr(n.Cond)
		thenB := s.encodeStmts(n.Body)
		var elseB []string
		if n.Else != nil {
			eb, ok := n.Else.(*ast.BlockStmt)
			if !ok {
				s.abort(n.Else, "expected block in else")
			}
			elseB = s.encodeStmts(eb)
		}
		return fmt.Sprintf("(.ifElse %s %s %s)", cond, encodeStmtSeq(thenB), encodeStmtSeq(elseB))
	case *ast.ForStmt:
		if n.Init == nil && n.Post == nil {
			cond := "none"
			if n.Cond != nil {
				cond = fmt.Sprintf("(some %s)", s.encodeExpr(n.Cond))
			}
			body := encodeStmtSeq(s.encodeStmts(n.Body))
			return fmt.Sprintf("(.whileLoop %s %s)", cond, body)
		}
		initStmt, ok := n.Init.(*ast.AssignStmt)
		postStmt, ok2 := n.Post.(*ast.IncDecStmt)
		if !ok || !ok2 {
			s.abort(n, "unsupported for loop header")
		}
		s.visited[initStmt] = true
		s.visited[postStmt] = true
		counter := s.variable(initStmt.Lhs[0])
		cond := s.encodeExpr(n.Cond)
		cmp, ok := un(n.Cond).(*ast.BinaryExpr)
		if !ok {
			s.abort(n.Cond, "expected comparison in counted loop")
		}
		lenCall, ok := un(cmp.Y).(*ast.CallExpr)
		if !ok || len(lenCall.Args) != 1 {
			s.abort(n.Cond, "expected len(base) in counted loop")
		}
		base := s.variable(lenCall.Args[0])
		body := encodeStmtSeq(s.encodeStmts(n.Body))
		return fmt.Sprintf("(.countedLoop %s %s %s %s)", encodeReg(counter), encodeReg(base), cond, body)
	default:
		s.abort(st, "unsupported statement")
		return ""
	}
}

func (s *serializer) resolveCallTarget(call *ast.CallExpr) (*types.Func, bool) {
	s.visited[call] = true
	switch fnExpr := un(call.Fun).(type) {
	case *ast.Ident:
		fn, ok := s.info.Uses[fnExpr].(*types.Func)
		if !ok {
			s.abort(call, "unresolved function identifier")
		}
		return fn, s.isInternalPkg(fn.Pkg())
	case *ast.SelectorExpr:
		s.visited[fnExpr] = true
		fn, ok := s.info.Uses[fnExpr.Sel].(*types.Func)
		if !ok {
			s.abort(call, "unresolved selector call")
		}
		return fn, s.isInternalPkg(fn.Pkg())
	default:
		s.abort(call, "indirect call is outside the subset")
		return nil, false
	}
}

func (s *serializer) encodeArgs(args []ast.Expr) string {
	out := make([]string, len(args))
	for i, arg := range args {
		out[i] = fmt.Sprintf("⟨%s,%d⟩", s.encodeExpr(arg), arg.Pos())
	}
	return "[" + strings.Join(out, ",") + "]"
}

func (s *serializer) recordExternalBoundary(fn *types.Func) int {
	pkgPath := fn.Pkg().Path()
	key := loader.BoundaryKey{Package: pkgPath, Symbol: fn.Name()}
	if b, ok := s.prog.ExplicitBoundaries[key]; ok {
		s.usedBoundaries[key] = b
		return b.ID
	}
	sig := fn.Type().(*types.Signature)
	nParams := sig.Params().Len()
	modes := make([]loader.ArgMode, 0, nParams)
	for i := 0; i < nParams; i++ {
		pt := types.Unalias(sig.Params().At(i).Type())
		if sig.Variadic() && i == nParams-1 {
			if sl, ok := pt.(*types.Slice); ok {
				pt = types.Unalias(sl.Elem())
			}
		}
		if !isAnyInterface(pt) && !s.isDataType(pt) {
			// Do not invent a contract for non-pure external functions; Lean will reject missing contract.
			return loader.BoundaryID(pkgPath, fn.Name())
		}
		modes = append(modes, loader.ArgData)
	}
	ret := loader.RetNone
	if sig.Results().Len() == 1 && s.isDataType(sig.Results().At(0).Type()) {
		ret = loader.RetData
	}
	b := loader.Boundary{
		ID:         loader.BoundaryID(pkgPath, fn.Name()),
		Package:    pkgPath,
		Symbol:     fn.Name(),
		Args:       modes,
		Variadic:   sig.Variadic(),
		Return:     ret,
		AllowSpawn: false,
		Inferred:   true,
	}
	s.usedBoundaries[key] = b
	return b.ID
}

func (s *serializer) isDataType(t types.Type) bool {
	t = types.Unalias(t)
	if basic(t) {
		return true
	}
	switch x := t.(type) {
	case *types.Array:
		return x.Len() > 0 && x.Len() <= (1<<31-1) && s.isDataType(x.Elem())
	case *types.Named:
		if !s.isInternalPkg(x.Obj().Pkg()) {
			return false
		}
		st, ok := x.Underlying().(*types.Struct)
		if !ok || st.NumFields() == 0 {
			return false
		}
		for i := 0; i < st.NumFields(); i++ {
			if !s.isDataType(st.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func (s *serializer) encodeCallStmt(call *ast.CallExpr, spawn bool) string {
	fn, internal := s.resolveCallTarget(call)
	args := s.encodeArgs(call.Args)
	if internal {
		if spawn {
			return fmt.Sprintf("(.goCall %s %s)", encodeSignature(fn), args)
		}
		return fmt.Sprintf("(.callStmt %s %s)", encodeSignature(fn), args)
	}
	bid := s.recordExternalBoundary(fn)
	if spawn {
		return fmt.Sprintf("(.goExtCall %d %s)", bid, args)
	}
	return fmt.Sprintf("(.extCallStmt %d %s)", bid, args)
}

func (s *serializer) encodeRhs(e ast.Expr) string {
	e = un(e)
	s.visited[e] = true
	switch n := e.(type) {
	case *ast.CallExpr:
		switch s.builtinName(n) {
		case "new":
			return ".allocNew"
		case "make":
			return ".allocMake"
		case "append":
			src := s.variable(n.Args[0])
			elem := s.encodeExpr(n.Args[1])
			return fmt.Sprintf("(.append %s %s)", encodeReg(src), elem)
		case "len":
			return fmt.Sprintf("(.pure %s)", s.encodeExpr(n))
		default:
			fn, internal := s.resolveCallTarget(n)
			args := s.encodeArgs(n.Args)
			if internal {
				return fmt.Sprintf("(.call %s %s)", encodeSignature(fn), args)
			}
			bid := s.recordExternalBoundary(fn)
			return fmt.Sprintf("(.extCall %d %s)", bid, args)
		}
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := s.variable(n.X)
			return fmt.Sprintf("(.recv %s)", encodeReg(ch))
		}
		return fmt.Sprintf("(.pure %s)", s.encodeExpr(n))
	default:
		return fmt.Sprintf("(.pure %s)", s.encodeExpr(e))
	}
}

func (s *serializer) encodeExpr(e ast.Expr) string {
	e = un(e)
	s.visited[e] = true
	switch n := e.(type) {
	case *ast.Ident:
		switch obj := s.info.Uses[n].(type) {
		case *types.Const:
			return ".constVal"
		case *types.Var:
			return fmt.Sprintf("(.varRead %s)", encodeReg(obj))
		default:
			s.abort(n, "unsupported identifier in expression")
		}
	case *ast.BasicLit:
		if n.Kind == token.INT && n.Value == "0" {
			return ".zeroLit"
		}
		return ".constVal"
	case *ast.UnaryExpr:
		return fmt.Sprintf("(.unary %s)", s.encodeExpr(n.X))
	case *ast.BinaryExpr:
		op := ".other"
		switch n.Op {
		case token.QUO, token.REM:
			v := s.info.Types[n.Y].Value
			if v != nil && v.Kind() == constant.Int && constant.Sign(v) != 0 {
				op = ".divNonZero"
			} else {
				op = ".divUnchecked"
			}
		case token.LEQ:
			op = ".leq"
		case token.LSS:
			op = ".lss"
		case token.LAND:
			op = ".land"
		}
		return fmt.Sprintf("(.binary %s %s %s)", op, s.encodeExpr(n.X), s.encodeExpr(n.Y))
	case *ast.CallExpr:
		if s.builtinName(n) != "len" || len(n.Args) != 1 {
			s.abort(n, "only len(v) is allowed inside a pure expression")
		}
		return fmt.Sprintf("(.lenOf %s)", encodeReg(s.variable(n.Args[0])))
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := s.info.Uses[pkgID].(*types.PkgName); ok {
				if _, ok := s.info.Uses[n.Sel].(*types.Const); ok {
					return ".constVal"
				}
				s.abort(n, "non-constant package selector in expression")
			}
		}
		return s.encodeReadAccess(n, nil)
	case *ast.StarExpr, *ast.IndexExpr:
		return s.encodeReadAccess(n, nil)
	case *ast.CompositeLit:
		if sel, ok := un(n.Type).(*ast.SelectorExpr); ok {
			s.visited[sel] = true
		}
		fields := ".structNil"
		for i := len(n.Elts) - 1; i >= 0; i-- {
			kv, ok := n.Elts[i].(*ast.KeyValueExpr)
			if !ok {
				s.abort(n.Elts[i], "expected keyed struct literal field")
			}
			fields = fmt.Sprintf("(.structCons %s %s)", s.encodeExpr(kv.Value), fields)
		}
		return fields
	default:
		s.abort(e, "unsupported expression")
	}
	return ""
}

func (s *serializer) encodeReadAccess(e ast.Expr, path []bool) string {
	e = un(e)
	s.visited[e] = true
	switch n := e.(type) {
	case *ast.Ident:
		return fmt.Sprintf("(.fieldRead %s %s)", encodeReg(s.variable(n)), encodePath(path))
	case *ast.SelectorExpr:
		sel := s.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || sel.Indirect() || len(sel.Index()) != 1 {
			s.abort(n, "invalid field selector")
		}
		st := types.Unalias(s.info.TypeOf(n.X)).Underlying().(*types.Struct)
		return s.encodeReadAccess(n.X, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		return fmt.Sprintf("(.deref %s %s)", encodeReg(s.variable(n.X)), encodePath(path))
	case *ast.IndexExpr:
		a := s.variable(n.X)
		if m, ok := types.Unalias(a.Type()).(*types.Map); ok {
			return fmt.Sprintf("(.mapLookup %s %s %s %s)", encodeReg(a), tag(m.Key()), s.encodeExpr(n.Index), encodePath(path))
		}
		if v := s.info.Types[n.Index].Value; v != nil {
			j, exact := constant.Int64Val(constant.ToInt(v))
			if !exact || j < 0 {
				s.abort(n.Index, "invalid constant index")
			}
			_ = s.encodeExpr(n.Index)
			return fmt.Sprintf("(.indexConst %s %d %s)", encodeReg(a), j, encodePath(path))
		}
		i := s.variable(n.Index)
		return fmt.Sprintf("(.indexVar %s %s %s)", encodeReg(a), encodeReg(i), encodePath(path))
	case *ast.CompositeLit:
		return s.encodeExpr(n)
	default:
		s.abort(e, "invalid read access path")
		return ""
	}
}

func (s *serializer) encodeLVal(e ast.Expr, path []bool) string {
	e = un(e)
	s.visited[e] = true
	switch n := e.(type) {
	case *ast.Ident:
		return fmt.Sprintf("(.varField %s %s)", encodeReg(s.variable(n)), encodePath(path))
	case *ast.SelectorExpr:
		sel := s.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || sel.Indirect() || len(sel.Index()) != 1 {
			s.abort(n, "invalid assignment selector")
		}
		st := types.Unalias(s.info.TypeOf(n.X)).Underlying().(*types.Struct)
		return s.encodeLVal(n.X, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		return fmt.Sprintf("(.deref %s %s)", encodeReg(s.variable(n.X)), encodePath(path))
	case *ast.IndexExpr:
		a := s.variable(n.X)
		if m, ok := types.Unalias(a.Type()).(*types.Map); ok {
			return fmt.Sprintf("(.mapEntry %s %s %s %s)", encodeReg(a), tag(m.Key()), s.encodeExpr(n.Index), encodePath(path))
		}
		if v := s.info.Types[n.Index].Value; v != nil {
			j, exact := constant.Int64Val(constant.ToInt(v))
			if !exact || j < 0 {
				s.abort(n.Index, "invalid constant index")
			}
			_ = s.encodeExpr(n.Index)
			return fmt.Sprintf("(.indexConst %s %d %s)", encodeReg(a), j, encodePath(path))
		}
		i := s.variable(n.Index)
		return fmt.Sprintf("(.indexVar %s %s %s)", encodeReg(a), encodeReg(i), encodePath(path))
	default:
		s.abort(e, "invalid assignment lvalue")
		return ""
	}
}

func encodeArgMode(m loader.ArgMode) string {
	switch m {
	case loader.ArgData:
		return ".data"
	case loader.ArgBorrow:
		return ".borrow"
	case loader.ArgChannel:
		return ".channel"
	default:
		panic("invalid arg mode")
	}
}

func encodeRetMode(m loader.RetMode) string {
	switch m {
	case loader.RetNone:
		return ".none"
	case loader.RetData:
		return ".data"
	case loader.RetFreshHandle:
		return ".freshHandle"
	case loader.RetFreshChannel:
		return ".freshChannel"
	default:
		panic("invalid ret mode")
	}
}

func (s *serializer) encodeBoundaries() []string {
	merged := make(map[loader.BoundaryKey]loader.Boundary, len(s.usedBoundaries)+len(s.prog.ExplicitBoundaries))
	for k, b := range s.prog.ExplicitBoundaries {
		merged[k] = b
	}
	for k, b := range s.usedBoundaries {
		merged[k] = b
	}
	list := make([]loader.Boundary, 0, len(merged))
	for _, b := range merged {
		list = append(list, b)
	}
	sort.Slice(list, func(i, j int) bool {
		if list[i].Package != list[j].Package {
			return list[i].Package < list[j].Package
		}
		return list[i].Symbol < list[j].Symbol
	})
	out := make([]string, len(list))
	for i, b := range list {
		modes := make([]string, len(b.Args))
		for j, m := range b.Args {
			modes[j] = encodeArgMode(m)
		}
		out[i] = fmt.Sprintf("⟨%d,[%s],%t,%s,%t⟩",
			b.ID, strings.Join(modes, ","), b.Variadic, encodeRetMode(b.Return), b.AllowSpawn)
	}
	return out
}
