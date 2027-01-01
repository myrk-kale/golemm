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
	LeanSProg      string
	FuncASTs       []string
	BoundariesLean string
	SHA256         string
}

type genericDeclInfo struct {
	decl  *ast.FuncDecl
	fnObj *types.Func
	pkg   *types.Package
	info  *types.Info
}

type monoItem struct {
	origFn  *types.Func
	targs   []types.Type
	typeEnv map[*types.TypeParam]types.Type
	sigID   int
	monoKey string
}

type capturedVar struct {
	obj types.Object
	pos token.Pos
}

type pendingClosure struct {
	lit      *ast.FuncLit
	captures []capturedVar
	sigID    int
	pkg      *types.Package
	info     *types.Info
	typeEnv  map[*types.TypeParam]types.Type
	monoKey  string
}

type serializer struct {
	prog            *loader.Program
	info            *types.Info
	pkg             *types.Package
	visited         map[ast.Node]bool
	usedBoundaries  map[loader.BoundaryKey]loader.Boundary
	typeEnv         map[*types.TypeParam]types.Type
	monoKey         string
	genericDecls    map[*types.Func]genericDeclInfo
	monoSeen        map[string]bool
	monoQueue       []monoItem
	pendingClosures []pendingClosure
}

func (s *serializer) subst(t types.Type) types.Type {
	return loader.SubstType(t, s.typeEnv)
}

func (s *serializer) typeOf(e ast.Expr) types.Type {
	return s.subst(s.info.TypeOf(e))
}

func (s *serializer) objType(v types.Object) types.Type {
	if v == nil {
		return nil
	}
	return s.subst(v.Type())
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

func formatGenericKey(base string, targs []types.Type) string {
	parts := make([]string, len(targs))
	for i, ta := range targs {
		parts[i] = loader.TypeKey(ta)
	}
	return base + "[" + strings.Join(parts, ",") + "]"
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
		genericDecls:   make(map[*types.Func]genericDeclInfo),
		monoSeen:       make(map[string]bool),
	}
	// Pass 1: index generic declarations across internal packages.
	for _, p := range prog.Packages {
		for _, f := range p.Files {
			for _, d := range f.Decls {
				if decl, ok := d.(*ast.FuncDecl); ok {
					if fnObj, ok := p.Info.Defs[decl.Name].(*types.Func); ok && isGenericFuncDecl(decl, fnObj) {
						s.genericDecls[fnObj] = genericDeclInfo{
							decl:  decl,
							fnObj: fnObj,
							pkg:   p.Types,
							info:  p.Info,
						}
					}
				}
			}
		}
	}
	// Pass 2: serialize non-generic functions and their lifted closures.
	var funcs []string
	for _, p := range prog.Packages {
		s.pkg = p.Types
		s.info = p.Info
		s.typeEnv = nil
		s.monoKey = ""
		s.visited = make(map[ast.Node]bool)
		for _, f := range p.Files {
			for _, d := range f.Decls {
				switch decl := d.(type) {
				case *ast.GenDecl:
					s.markVisited(decl)
				case *ast.FuncDecl:
					if fnObj, ok := p.Info.Defs[decl.Name].(*types.Func); ok && isGenericFuncDecl(decl, fnObj) {
						s.markVisited(decl)
						continue
					}
					funcs = append(funcs, s.encodeFunc(decl, 0, nil))
					s.drainClosures(&funcs)
				default:
					s.abort(d, "unsupported top-level declaration")
				}
			}
			s.verifyCoverage(f)
		}
	}
	// Pass 3: serialize monomorphized generic functions/methods in FIFO order.
	for len(s.monoQueue) > 0 {
		item := s.monoQueue[0]
		s.monoQueue = s.monoQueue[1:]
		gd, ok := s.genericDecls[item.origFn]
		if !ok {
			panic("missing generic declaration in frontend for " + item.origFn.FullName())
		}
		s.pkg = gd.pkg
		s.info = gd.info
		s.typeEnv = item.typeEnv
		s.monoKey = item.monoKey
		s.visited = make(map[ast.Node]bool)
		funcs = append(funcs, s.encodeFunc(gd.decl, item.sigID, item.targs))
		s.drainClosures(&funcs)
	}
	boundaries := s.encodeBoundaries()
	boundariesLean := "[" + strings.Join(boundaries, ",") + "]"
	lean := fmt.Sprintf("⟨[%s],%s⟩", strings.Join(funcs, ","), boundariesLean)
	return Artifact{
		LeanSProg:      lean,
		FuncASTs:       funcs,
		BoundariesLean: boundariesLean,
		SHA256:         fmt.Sprintf("%x", sha256.Sum256([]byte(lean))),
	}, nil
}

func (s *serializer) markVisited(root ast.Node) {
	ast.Inspect(root, func(n ast.Node) bool {
		if n != nil {
			s.visited[n] = true
		}
		return true
	})
}

func (s *serializer) drainClosures(funcs *[]string) {
	for len(s.pendingClosures) > 0 {
		cl := s.pendingClosures[0]
		s.pendingClosures = s.pendingClosures[1:]
		savedPkg, savedInfo, savedEnv, savedKey := s.pkg, s.info, s.typeEnv, s.monoKey
		s.pkg = cl.pkg
		s.info = cl.info
		s.typeEnv = cl.typeEnv
		s.monoKey = cl.monoKey
		*funcs = append(*funcs, s.encodeClosure(cl))
		s.pkg, s.info, s.typeEnv, s.monoKey = savedPkg, savedInfo, savedEnv, savedKey
	}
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
			if x.Op != token.ARROW && x.Op != token.AND {
				return true
			}
		case *ast.SelectorExpr:
			if s.info.Types[x].IsType() {
				return true
			}
		case *ast.IndexExpr:
			if s.info.Types[x].IsType() {
				return true
			}
		case *ast.IndexListExpr:
			if s.info.Types[x].IsType() {
				return true
			}
		case ast.Stmt, *ast.CallExpr, *ast.FuncLit:
		default:
			return true
		}
		s.abort(n, "unaccounted AST node in independent frontend serializer")
		return false
	})
}

func un(e ast.Expr) ast.Expr { return ast.Unparen(e) }

func isErrorType(t types.Type) bool {
	if t == nil {
		return false
	}
	return types.Identical(types.Unalias(t), types.Universe.Lookup("error").Type())
}

func basic(t types.Type) bool {
	b, ok := types.Unalias(t).(*types.Basic)
	if !ok {
		return false
	}
	k := b.Kind()
	return (k >= types.Bool && k <= types.Uint64) || k == types.Float32 || k == types.Float64 || k == types.String
}

func isFloatType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	return b.Kind() == types.Float32 || b.Kind() == types.Float64 || b.Kind() == types.UntypedFloat
}

func isUnsignedType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	return b.Kind() >= types.Uint && b.Kind() <= types.Uint64
}

func isIntegerType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	if !ok {
		return false
	}
	return (b.Kind() >= types.Int && b.Kind() <= types.Uint64) || b.Kind() == types.UntypedInt || b.Kind() == types.UntypedRune
}

func isByteSliceType(t types.Type) bool {
	sl, ok := types.Unalias(t).(*types.Slice)
	if !ok {
		return false
	}
	b, ok := types.Unalias(sl.Elem()).(*types.Basic)
	return ok && b.Kind() == types.Uint8
}

func isStringType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := types.Unalias(t).Underlying().(*types.Basic)
	return ok && (b.Kind() == types.String || b.Kind() == types.UntypedString)
}

func isSequence(t types.Type) bool {
	if t == nil {
		return false
	}
	u := types.Unalias(t)
	switch u.(type) {
	case *types.Slice, *types.Array:
		return true
	}
	if b, ok := u.Underlying().(*types.Basic); ok && b.Kind() == types.String {
		return true
	}
	return false
}

func isAnyInterface(t types.Type) bool {
	iface, ok := types.Unalias(t).(*types.Interface)
	return ok && iface.NumMethods() == 0 && iface.IsMethodSet()
}

func (s *serializer) keyTag(t types.Type) string {
	if _, key, ok := s.prog.MatchOpaqueType(t); ok {
		return strconv.Itoa(loader.OpaqueTag(key))
	}
	u := types.Unalias(t)
	if n, ok := u.(*types.Named); ok {
		return strconv.Itoa(loader.MonoTag(n))
	}
	return strconv.Itoa(int(u.(*types.Basic).Kind()))
}

func tag(t types.Type) string { return strconv.Itoa(int(types.Unalias(t).(*types.Basic).Kind())) }

func isEmptyStruct(t types.Type) bool {
	if t == nil {
		return false
	}
	st, ok := types.Unalias(t).(*types.Struct)
	return ok && st.NumFields() == 0
}

func (s *serializer) structRole(t types.Type) (int, bool) {
	return s.structRoleSeen(t, nil)
}

func (s *serializer) structRoleSeen(t types.Type, seen map[string]bool) (int, bool) {
	n, ok := types.Unalias(t).(*types.Named)
	if !ok || !s.isInternalPkg(n.Obj().Pkg()) {
		return 0, false
	}
	st, ok := n.Underlying().(*types.Struct)
	if !ok || st.NumFields() == 0 {
		return 0, false
	}
	tk := loader.TypeKey(n)
	if seen[tk] {
		return 1, true
	}
	if seen == nil {
		seen = make(map[string]bool)
	}
	seen[tk] = true
	defer delete(seen, tk)

	hasChannel := false
	for i := 0; i < st.NumFields(); i++ {
		fr := s.typeRoleSeen(st.Field(i).Type(), seen)
		switch fr {
		case 1, 3:
			return 1, true
		case 2:
			hasChannel = true
		}
	}
	if hasChannel {
		return 2, true
	}
	return 0, true
}

func (s *serializer) isHandleType(t types.Type) bool {
	if t == nil || isErrorType(t) {
		return false
	}
	r := s.typeRole(t)
	return r == 1 || r == 2
}

func (s *serializer) fieldDataShape(t types.Type) string {
	if s.isHandleType(t) {
		return "(.atom 50)"
	}
	return s.dataShape(t)
}

func (s *serializer) structDataShape(x *types.Named) string {
	st := x.Underlying().(*types.Struct)
	fields := s.fieldDataShape(st.Field(st.NumFields() - 1).Type())
	for i := st.NumFields() - 2; i >= 0; i-- {
		fields = "(.pair " + s.fieldDataShape(st.Field(i).Type()) + " " + fields + ")"
	}
	return fmt.Sprintf("(.pair (.atom %d) %s)", loader.MonoTag(x), fields)
}

func (s *serializer) dataShape(t types.Type) string {
	if isEmptyStruct(t) {
		return "(.atom 98)"
	}
	if isErrorType(t) {
		return "(.atom 99)"
	}
	if _, key, ok := s.prog.MatchOpaqueType(t); ok {
		return fmt.Sprintf("(.atom %d)", loader.OpaqueTag(key))
	}
	switch x := types.Unalias(t).(type) {
	case *types.Basic:
		if x.Kind() == types.String {
			return ".text"
		}
		return "(.atom " + tag(x) + ")"
	case *types.Array:
		return fmt.Sprintf("(.array %d %s)", x.Len(), s.dataShape(x.Elem()))
	case *types.Named:
		if b, ok := x.Underlying().(*types.Basic); ok {
			if b.Kind() == types.String {
				return ".text"
			}
			return fmt.Sprintf("(.atom %d)", loader.MonoTag(x))
		}
		return s.structDataShape(x)
	default:
		panic("unsupported data shape in frontend: " + t.String())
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

func (s *serializer) shape(t types.Type) (string, string) {
	if isEmptyStruct(t) {
		return ".local", "(.atom 98)"
	}
	if isErrorType(t) {
		return ".local", "(.atom 99)"
	}
	if ot, key, ok := s.prog.MatchOpaqueType(t); ok {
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
				return ".cell", s.structDataShape(n)
			}
		}
		return ".cell", s.dataShape(x.Elem())
	case *types.Slice:
		return ".buffer", s.dataShape(x.Elem())
	case *types.Array:
		return fmt.Sprintf("(.array %d)", x.Len()), s.dataShape(x.Elem())
	case *types.Chan:
		return ".channel", s.fieldDataShape(x.Elem())
	case *types.Map:
		return "(.dict " + s.keyTag(x.Key()) + ")", s.dataShape(x.Elem())
	case *types.Basic:
		if x.Kind() == types.Int {
			return ".integer", s.dataShape(x)
		}
		if x.Kind() == types.String {
			return ".text", s.dataShape(types.Typ[types.Uint8])
		}
	case *types.Named:
		if b, ok := x.Underlying().(*types.Basic); ok && b.Kind() == types.String {
			return ".text", s.dataShape(types.Typ[types.Uint8])
		}
		if sr, ok := s.structRole(x); ok {
			switch sr {
			case 1:
				return ".cell", s.structDataShape(x)
			case 2:
				return ".channel", fmt.Sprintf("(.atom %d)", loader.MonoTag(x))
			default:
				return ".local", s.structDataShape(x)
			}
		}
	}
	return ".local", s.dataShape(t)
}

func (s *serializer) encodeReg(v types.Object) string {
	kind, elem := s.shape(s.objType(v))
	return fmt.Sprintf("⟨0,%d,⟨%s,%s⟩⟩", v.Pos(), kind, elem)
}

func encodePath(path []bool) string {
	bits := make([]string, len(path))
	for i, b := range path {
		bits[i] = strconv.FormatBool(b)
	}
	return "[" + strings.Join(bits, ",") + "]"
}

func (s *serializer) typeRole(t types.Type) int {
	return s.typeRoleSeen(t, nil)
}

func (s *serializer) typeRoleSeen(t types.Type, seen map[string]bool) int {
	if t == nil || isErrorType(t) {
		return 0
	}
	if ot, _, ok := s.prog.MatchOpaqueType(t); ok {
		switch ot.Mode {
		case loader.OpaqueValue:
			return 0
		case loader.OpaqueConfined:
			return 1
		case loader.OpaqueShared:
			return 2
		}
	}
	u := types.Unalias(t)
	switch u.(type) {
	case *types.Chan:
		return 2
	case *types.Signature:
		return 3
	case *types.Pointer, *types.Slice, *types.Map:
		return 1
	}
	if sr, ok := s.structRoleSeen(u, seen); ok {
		return sr
	}
	return 0
}

func (s *serializer) encodeSignature(fn *types.Func) string {
	return s.encodeSignatureWith(int(fn.Pos()), fn.Type().(*types.Signature))
}

func (s *serializer) encodeSignatureWith(sigID int, sig *types.Signature) string {
	args := make([]string, 0, sig.Params().Len()+1)
	if sig.Recv() != nil {
		args = append(args, strconv.Itoa(s.typeRole(s.subst(sig.Recv().Type()))))
	}
	for i := 0; i < sig.Params().Len(); i++ {
		args = append(args, strconv.Itoa(s.typeRole(s.subst(sig.Params().At(i).Type()))))
	}
	return fmt.Sprintf("⟨%d,[%s],%t⟩", sigID, strings.Join(args, ","), sig.Results().Len() != 0)
}

func encodeStmtSeq(stmts []string) string {
	out := ".nil"
	for i := len(stmts) - 1; i >= 0; i-- {
		out = fmt.Sprintf("(.cons %s %s)", stmts[i], out)
	}
	return out
}

func (s *serializer) encodeExprList(exprs []ast.Expr) string {
	out := ".structNil"
	for i := len(exprs) - 1; i >= 0; i-- {
		out = fmt.Sprintf("(.structCons %s %s)", s.encodeExpr(exprs[i]), out)
	}
	return out
}

func (s *serializer) encodeFunc(n *ast.FuncDecl, sigID int, _ []types.Type) string {
	fn := s.info.Defs[n.Name].(*types.Func)
	if sigID == 0 {
		sigID = int(fn.Pos())
	}
	var params []string
	if n.Recv != nil {
		for _, field := range n.Recv.List {
			for _, id := range field.Names {
				params = append(params, s.encodeReg(s.info.Defs[id]))
			}
		}
	}
	for _, field := range n.Type.Params.List {
		for _, id := range field.Names {
			params = append(params, s.encodeReg(s.info.Defs[id]))
		}
	}
	body := encodeStmtSeq(s.encodeStmts(n.Body))
	return fmt.Sprintf("⟨%s,[%s],%s⟩", s.encodeSignatureWith(sigID, fn.Type().(*types.Signature)), strings.Join(params, ","), body)
}

func (s *serializer) encodeClosure(cl pendingClosure) string {
	var params []string
	var argRoles []string
	for _, capVar := range cl.captures {
		params = append(params, s.encodeReg(capVar.obj))
		argRoles = append(argRoles, strconv.Itoa(s.typeRole(s.objType(capVar.obj))))
	}
	sig := s.typeOf(cl.lit).(*types.Signature)
	if cl.lit.Type.Params != nil {
		for _, field := range cl.lit.Type.Params.List {
			for _, id := range field.Names {
				params = append(params, s.encodeReg(s.info.Defs[id]))
			}
		}
	}
	for i := 0; i < sig.Params().Len(); i++ {
		argRoles = append(argRoles, strconv.Itoa(s.typeRole(sig.Params().At(i).Type())))
	}
	sigTerm := fmt.Sprintf("⟨%d,[%s],%t⟩", cl.sigID, strings.Join(argRoles, ","), sig.Results().Len() != 0)
	body := encodeStmtSeq(s.encodeStmts(cl.lit.Body))
	return fmt.Sprintf("⟨%s,[%s],%s⟩", sigTerm, strings.Join(params, ","), body)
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

func isCompoundToken(tok token.Token) bool {
	switch tok {
	case token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN,
		token.AND_ASSIGN, token.OR_ASSIGN, token.XOR_ASSIGN, token.SHL_ASSIGN, token.SHR_ASSIGN, token.AND_NOT_ASSIGN:
		return true
	}
	return false
}

func zeroLit(e ast.Expr) bool {
	l, ok := un(e).(*ast.BasicLit)
	return ok && l.Kind == token.INT && l.Value == "0"
}

func (s *serializer) isCountedLoop(n *ast.ForStmt) (types.Object, types.Object, bool) {
	initStmt, ok := n.Init.(*ast.AssignStmt)
	postStmt, ok2 := n.Post.(*ast.IncDecStmt)
	if !ok || !ok2 || initStmt.Tok != token.DEFINE || len(initStmt.Lhs) != 1 || len(initStmt.Rhs) != 1 ||
		!zeroLit(initStmt.Rhs[0]) || postStmt.Tok != token.INC || n.Cond == nil {
		return nil, nil, false
	}
	cmp, ok := un(n.Cond).(*ast.BinaryExpr)
	if !ok {
		return nil, nil, false
	}
	var idExpr, lenExpr ast.Expr
	switch cmp.Op {
	case token.LSS:
		idExpr, lenExpr = cmp.X, cmp.Y
	case token.GTR:
		lenExpr, idExpr = cmp.X, cmp.Y
	default:
		return nil, nil, false
	}
	id, ok := un(idExpr).(*ast.Ident)
	if !ok {
		return nil, nil, false
	}
	iObj, ok := s.info.Uses[id].(*types.Var)
	if !ok || s.objType(iObj) != types.Typ[types.Int] {
		return nil, nil, false
	}
	lenCall, ok := un(lenExpr).(*ast.CallExpr)
	if !ok || s.builtinName(lenCall) != "len" || len(lenCall.Args) != 1 {
		return nil, nil, false
	}
	baseID, ok := un(lenCall.Args[0]).(*ast.Ident)
	if !ok {
		return nil, nil, false
	}
	baseObj, ok := s.info.ObjectOf(baseID).(*types.Var)
	if !ok || baseObj.IsField() || !isSequence(s.objType(baseObj)) {
		return nil, nil, false
	}
	initID, ok1 := un(initStmt.Lhs[0]).(*ast.Ident)
	postID, ok2 := un(postStmt.X).(*ast.Ident)
	if !ok1 || !ok2 || s.info.ObjectOf(initID) != iObj || s.info.ObjectOf(postID) != iObj {
		return nil, nil, false
	}
	return iObj, baseObj, true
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
			return fmt.Sprintf("(.varZero %s)", s.encodeReg(dst))
		}
		return fmt.Sprintf("(.varInit %s %s)", s.encodeReg(dst), s.encodeRhs(vs.Values[0]))
	case *ast.AssignStmt:
		if isCompoundToken(n.Tok) {
			rhs := s.encodeExpr(n.Rhs[0])
			if id, ok := un(n.Lhs[0]).(*ast.Ident); ok {
				return fmt.Sprintf("(.compound %s %s)", s.encodeReg(s.info.ObjectOf(id)), rhs)
			}
			lhs := s.encodeLVal(n.Lhs[0], nil)
			return fmt.Sprintf("(.compoundLVal %s %s)", lhs, rhs)
		}
		if len(n.Lhs) > 1 {
			dsts := make([]string, len(n.Lhs))
			for i, lhs := range n.Lhs {
				id, ok := un(lhs).(*ast.Ident)
				if !ok {
					s.abort(lhs, "expected identifier in multi-assign")
				}
				if id.Name == "_" {
					dsts[i] = "none"
				} else {
					dsts[i] = fmt.Sprintf("(some %s)", s.encodeReg(s.info.ObjectOf(id)))
				}
			}
			return fmt.Sprintf("(.multiAssign [%s] %s)", strings.Join(dsts, ","), s.encodeMultiRhs(n.Rhs[0]))
		}
		if id, ok := un(n.Lhs[0]).(*ast.Ident); ok {
			dst := s.info.ObjectOf(id)
			return fmt.Sprintf("(.assignVar %s %s)", s.encodeReg(dst), s.encodeRhs(n.Rhs[0]))
		}
		if base, ok := s.isFieldHandleWrite(n.Lhs[0]); ok {
			s.visited[un(n.Lhs[0])] = true
			return fmt.Sprintf("(.assignFieldHandle %s %d %s %d)", s.encodeReg(base), n.Lhs[0].Pos(), s.encodeExpr(n.Rhs[0]), n.Rhs[0].Pos())
		}
		rhs := s.encodeExpr(n.Rhs[0])
		lhs := s.encodeLVal(n.Lhs[0], nil)
		return fmt.Sprintf("(.assignLVal %s %s)", lhs, rhs)
	case *ast.IncDecStmt:
		if id, ok := un(n.X).(*ast.Ident); ok {
			return fmt.Sprintf("(.incDec %s)", s.encodeReg(s.info.ObjectOf(id)))
		}
		return fmt.Sprintf("(.incDecLVal %s)", s.encodeLVal(n.X, nil))
	case *ast.ExprStmt:
		call, ok := un(n.X).(*ast.CallExpr)
		if !ok {
			s.abort(n, "expected call statement")
		}
		if built, ok := s.encodeBuiltinStmt(call); ok {
			return built
		}
		return s.encodeCallStmt(call, false, false)
	case *ast.GoStmt:
		return s.encodeCallStmt(n.Call, true, false)
	case *ast.DeferStmt:
		return s.encodeCallStmt(n.Call, false, true)
	case *ast.SendStmt:
		ch := s.variable(n.Chan)
		if ct, ok := types.Unalias(s.objType(ch)).(*types.Chan); ok && s.typeRole(ct.Elem()) == 1 {
			src := s.variable(n.Value)
			s.visited[un(n.Value)] = true
			return fmt.Sprintf("(.sendMove %s %s)", s.encodeReg(ch), s.encodeReg(src))
		}
		val := s.encodeExpr(n.Value)
		return fmt.Sprintf("(.send %s %s)", s.encodeReg(ch), val)
	case *ast.ReturnStmt:
		if len(n.Results) == 1 {
			if call, ok := un(n.Results[0]).(*ast.CallExpr); ok && !s.info.Types[call.Fun].IsType() && s.builtinName(call) == "" {
				if tuple, ok := s.typeOf(call).(*types.Tuple); ok && tuple.Len() > 1 {
					t := s.resolveCallTarget(call)
					args := s.encodeArgs(t.recvExpr, call.Args)
					if t.internal {
						return fmt.Sprintf("(.retCall %s %s)", t.sigTerm, args)
					}
					bid := s.recordExternalBoundary(t)
					retRoles := make([]string, tuple.Len())
					for i := 0; i < tuple.Len(); i++ {
						retRoles[i] = strconv.Itoa(s.typeRole(tuple.At(i).Type()))
					}
					return fmt.Sprintf("(.retExtCall %d %s [%s])", bid, args, strings.Join(retRoles, ","))
				}
			}
		}
		return fmt.Sprintf("(.ret %s)", s.encodeExprList(n.Results))
	case *ast.IfStmt:
		cond := s.encodeExpr(n.Cond)
		thenB := encodeStmtSeq(s.encodeStmts(n.Body))
		elseB := ".nil"
		if n.Else != nil {
			switch el := n.Else.(type) {
			case *ast.BlockStmt:
				elseB = encodeStmtSeq(s.encodeStmts(el))
			case *ast.IfStmt:
				elseB = s.encodeStmt(el)
			default:
				s.abort(n.Else, "expected block or else-if")
			}
		}
		ifTerm := fmt.Sprintf("(.ifElse %s %s %s)", cond, thenB, elseB)
		if n.Init != nil {
			return fmt.Sprintf("(.block (.cons %s (.cons %s .nil)))", s.encodeStmt(n.Init), ifTerm)
		}
		return ifTerm
	case *ast.SwitchStmt:
		tagOpt := "none"
		if n.Tag != nil {
			tagOpt = fmt.Sprintf("(some %s)", s.encodeExpr(n.Tag))
		}
		s.visited[n.Body] = true
		cases := ".nil"
		for i := len(n.Body.List) - 1; i >= 0; i-- {
			cc, ok := n.Body.List[i].(*ast.CaseClause)
			if !ok {
				s.abort(n.Body.List[i], "expected case clause")
			}
			s.visited[cc] = true
			condsOpt := "none"
			if len(cc.List) > 0 {
				condsOpt = fmt.Sprintf("(some %s)", s.encodeExprList(cc.List))
			}
			bodyStmts := make([]string, len(cc.Body))
			for j, bs := range cc.Body {
				bodyStmts[j] = s.encodeStmt(bs)
			}
			cases = fmt.Sprintf("(.caseBranch %s %s %s)", condsOpt, encodeStmtSeq(bodyStmts), cases)
		}
		swTerm := fmt.Sprintf("(.switchStmt %s %s)", tagOpt, cases)
		if n.Init != nil {
			return fmt.Sprintf("(.block (.cons %s (.cons %s .nil)))", s.encodeStmt(n.Init), swTerm)
		}
		return swTerm
	case *ast.ForStmt:
		if n.Init == nil && n.Post == nil {
			cond := "none"
			if n.Cond != nil {
				cond = fmt.Sprintf("(some %s)", s.encodeExpr(n.Cond))
			}
			body := encodeStmtSeq(s.encodeStmts(n.Body))
			return fmt.Sprintf("(.whileLoop %s %s)", cond, body)
		}
		if counter, base, ok := s.isCountedLoop(n); ok {
			s.visited[n.Init] = true
			s.visited[n.Post] = true
			cond := s.encodeExpr(n.Cond)
			body := encodeStmtSeq(s.encodeStmts(n.Body))
			return fmt.Sprintf("(.countedLoop %s %s %s %s)", s.encodeReg(counter), s.encodeReg(base), cond, body)
		}
		initS := ".nil"
		if n.Init != nil {
			initS = s.encodeStmt(n.Init)
		}
		condOpt := "none"
		if n.Cond != nil {
			condOpt = fmt.Sprintf("(some %s)", s.encodeExpr(n.Cond))
		}
		postS := ".nil"
		if n.Post != nil {
			postS = s.encodeStmt(n.Post)
		}
		body := encodeStmtSeq(s.encodeStmts(n.Body))
		return fmt.Sprintf("(.forLoop %s %s %s %s)", initS, condOpt, postS, body)
	case *ast.RangeStmt:
		srcOpt := "none"
		intOpt := "none"
		if isIntegerType(s.typeOf(n.X)) {
			intOpt = fmt.Sprintf("(some %s)", s.encodeExpr(n.X))
		} else {
			src := s.variable(n.X)
			srcOpt = fmt.Sprintf("(some (%s,%d))", s.encodeReg(src), n.X.Pos())
		}
		kOpt := "none"
		if n.Key != nil {
			if id, ok := un(n.Key).(*ast.Ident); ok && id.Name != "_" {
				kOpt = fmt.Sprintf("(some %s)", s.encodeReg(s.info.ObjectOf(id)))
			}
		}
		vOpt := "none"
		if n.Value != nil {
			if id, ok := un(n.Value).(*ast.Ident); ok && id.Name != "_" {
				vOpt = fmt.Sprintf("(some %s)", s.encodeReg(s.info.ObjectOf(id)))
			}
		}
		body := encodeStmtSeq(s.encodeStmts(n.Body))
		return fmt.Sprintf("(.rangeLoop %s %s %s %s %s)", srcOpt, intOpt, kOpt, vOpt, body)
	case *ast.SelectStmt:
		s.visited[n.Body] = true
		cases := ".nil"
		for i := len(n.Body.List) - 1; i >= 0; i-- {
			cc, ok := n.Body.List[i].(*ast.CommClause)
			if !ok {
				s.abort(n.Body.List[i], "expected comm clause")
			}
			s.visited[cc] = true
			bodyStmts := make([]string, len(cc.Body))
			for j, bs := range cc.Body {
				bodyStmts[j] = s.encodeStmt(bs)
			}
			bodySeq := encodeStmtSeq(bodyStmts)
			if cc.Comm == nil {
				cases = fmt.Sprintf("(.selectDefault %s %s)", bodySeq, cases)
				continue
			}
			s.visited[cc.Comm] = true
			switch comm := cc.Comm.(type) {
			case *ast.SendStmt:
				ch := s.variable(comm.Chan)
				if ct, ok := types.Unalias(s.objType(ch)).(*types.Chan); ok && s.typeRole(ct.Elem()) == 1 {
					src := s.variable(comm.Value)
					s.visited[un(comm.Value)] = true
					cases = fmt.Sprintf("(.selectSendMove %s %s %s %s)", s.encodeReg(ch), s.encodeReg(src), bodySeq, cases)
				} else {
					val := s.encodeExpr(comm.Value)
					cases = fmt.Sprintf("(.selectSend %s %s %s %s)", s.encodeReg(ch), val, bodySeq, cases)
				}
			case *ast.ExprStmt:
				u, ok := un(comm.X).(*ast.UnaryExpr)
				if !ok || u.Op != token.ARROW {
					s.abort(comm, "expected <-ch in select case")
				}
				s.visited[u] = true
				ch := s.variable(u.X)
				cases = fmt.Sprintf("(.selectRecv %s none %s %s)", s.encodeReg(ch), bodySeq, cases)
			case *ast.AssignStmt:
				u, ok := un(comm.Rhs[0]).(*ast.UnaryExpr)
				if !ok || u.Op != token.ARROW {
					s.abort(comm, "expected <-ch in select assign")
				}
				s.visited[u] = true
				ch := s.variable(u.X)
				dstOpt := "none"
				if id, ok := un(comm.Lhs[0]).(*ast.Ident); ok && id.Name != "_" {
					dstOpt = fmt.Sprintf("(some %s)", s.encodeReg(s.info.ObjectOf(id)))
				}
				cases = fmt.Sprintf("(.selectRecv %s %s %s %s)", s.encodeReg(ch), dstOpt, bodySeq, cases)
			default:
				s.abort(comm, "unsupported select comm")
			}
		}
		return fmt.Sprintf("(.selectStmt %s)", cases)
	case *ast.BranchStmt:
		if n.Tok == token.BREAK {
			return ".breakStmt"
		}
		if n.Tok == token.CONTINUE {
			return ".continueStmt"
		}
		s.abort(n, "unsupported branch statement")
		return ""
	default:
		s.abort(st, "unsupported statement")
		return ""
	}
}

func (s *serializer) encodeBuiltinStmt(call *ast.CallExpr) (string, bool) {
	switch s.builtinName(call) {
	case "delete":
		s.visited[call] = true
		m := s.variable(call.Args[0])
		mt := types.Unalias(s.objType(m)).(*types.Map)
		return fmt.Sprintf("(.deleteMap %s %s %s)", s.encodeReg(m), s.keyTag(mt.Key()), s.encodeExpr(call.Args[1])), true
	case "close":
		s.visited[call] = true
		ch := s.variable(call.Args[0])
		return fmt.Sprintf("(.closeChan %s)", s.encodeReg(ch)), true
	case "clear":
		s.visited[call] = true
		src := s.variable(call.Args[0])
		return fmt.Sprintf("(.clearCol %s %d)", s.encodeReg(src), call.Args[0].Pos()), true
	case "copy":
		s.visited[call] = true
		dstSlice := s.variable(call.Args[0])
		return fmt.Sprintf("(.copyStmt %s %d %s %d)", s.encodeReg(dstSlice), call.Args[0].Pos(), s.encodeExpr(call.Args[1]), call.Args[1].Pos()), true
	}
	return "", false
}

type callTarget struct {
	fn       *types.Func
	callSig  *types.Signature
	sigTerm  string
	internal bool
	pkgPath  string
	symbol   string
	recvExpr ast.Expr
}

func (s *serializer) isStructFieldHandle(sel *ast.SelectorExpr) (types.Object, int, bool) {
	info := s.info.Selections[sel]
	if info == nil || info.Kind() != types.FieldVal || len(info.Index()) != 1 {
		return nil, 0, false
	}
	id, ok := un(sel.X).(*ast.Ident)
	if !ok {
		return nil, 0, false
	}
	base, ok := s.info.ObjectOf(id).(*types.Var)
	if !ok || base.IsField() {
		return nil, 0, false
	}
	baseType := types.Unalias(s.objType(base))
	fieldType := s.typeOf(sel)
	if sr, ok := s.structRole(baseType); ok {
		if sr == 2 {
			return base, s.typeRole(fieldType), true
		}
		if sr == 1 && s.isHandleType(fieldType) {
			return base, s.typeRole(fieldType), true
		}
	}
	if pt, ok := baseType.(*types.Pointer); ok {
		if sr, ok := s.structRole(pt.Elem()); ok && sr == 1 && s.isHandleType(fieldType) {
			return base, s.typeRole(fieldType), true
		}
	}
	return nil, 0, false
}

func (s *serializer) isFieldHandleWrite(lhs ast.Expr) (types.Object, bool) {
	sel, ok := un(lhs).(*ast.SelectorExpr)
	if !ok {
		return nil, false
	}
	info := s.info.Selections[sel]
	if info == nil || info.Kind() != types.FieldVal || len(info.Index()) != 1 {
		return nil, false
	}
	id, ok := un(sel.X).(*ast.Ident)
	if !ok {
		return nil, false
	}
	base, ok := s.info.ObjectOf(id).(*types.Var)
	if !ok || base.IsField() {
		return nil, false
	}
	baseType := types.Unalias(s.objType(base))
	fieldType := s.typeOf(sel)
	if sr, ok := s.structRole(baseType); ok && sr == 1 && s.isHandleType(fieldType) {
		return base, true
	}
	if pt, ok := baseType.(*types.Pointer); ok {
		if sr, ok := s.structRole(pt.Elem()); ok && sr == 1 && s.isHandleType(fieldType) {
			return base, true
		}
	}
	return nil, false
}

func (s *serializer) unwrapGenericExpr(e ast.Expr) ast.Expr {
	switch x := un(e).(type) {
	case *ast.IndexExpr:
		if !s.info.Types[x].IsType() {
			s.visited[x] = true
			s.markVisited(x.Index)
			return un(x.X)
		}
	case *ast.IndexListExpr:
		if !s.info.Types[x].IsType() {
			s.visited[x] = true
			for _, idx := range x.Indices {
				s.markVisited(idx)
			}
			return un(x.X)
		}
	}
	return un(e)
}

func (s *serializer) resolveInternalFuncSigTerm(site ast.Node, fn *types.Func, fnIdent *ast.Ident) string {
	origFn := fn.Origin()
	origSig := origFn.Type().(*types.Signature)
	tp := origSig.TypeParams()
	if tp == nil || tp.Len() == 0 {
		return s.encodeSignature(origFn)
	}
	inst, ok := s.info.Instances[fnIdent]
	if !ok || inst.TypeArgs == nil || inst.TypeArgs.Len() != tp.Len() {
		s.abort(site, "unresolved generic function instantiation")
	}
	targs := make([]types.Type, tp.Len())
	env := make(map[*types.TypeParam]types.Type, tp.Len())
	for i := 0; i < tp.Len(); i++ {
		ta := s.subst(inst.TypeArgs.At(i))
		targs[i] = ta
		env[tp.At(i)] = ta
	}
	return s.enqueueMono(origFn, targs, env)
}

func (s *serializer) resolveInternalMethodSigTerm(site ast.Node, fn *types.Func, concreteRecv types.Type) string {
	origFn := fn.Origin()
	origSig := origFn.Type().(*types.Signature)
	rtp := origSig.RecvTypeParams()
	if rtp == nil || rtp.Len() == 0 {
		return s.encodeSignature(origFn)
	}
	u := types.Unalias(concreteRecv)
	if pt, ok := u.(*types.Pointer); ok {
		u = types.Unalias(pt.Elem())
	}
	named, ok := u.(*types.Named)
	if !ok || named.TypeArgs() == nil || named.TypeArgs().Len() != rtp.Len() {
		s.abort(site, "unresolved generic method instantiation")
	}
	targs := make([]types.Type, rtp.Len())
	env := make(map[*types.TypeParam]types.Type, rtp.Len())
	for i := 0; i < rtp.Len(); i++ {
		ta := s.subst(named.TypeArgs().At(i))
		targs[i] = ta
		env[rtp.At(i)] = ta
	}
	return s.enqueueMono(origFn, targs, env)
}

func (s *serializer) enqueueMono(origFn *types.Func, targs []types.Type, env map[*types.TypeParam]types.Type) string {
	sigID := loader.MonoSigID(origFn, targs)
	monoKey := formatGenericKey(origFn.FullName(), targs)
	if !s.monoSeen[monoKey] {
		s.monoSeen[monoKey] = true
		s.monoQueue = append(s.monoQueue, monoItem{
			origFn:  origFn,
			targs:   targs,
			typeEnv: env,
			sigID:   sigID,
			monoKey: monoKey,
		})
	}
	origSig := origFn.Type().(*types.Signature)
	subSig := loader.SubstType(origSig, env).(*types.Signature)
	args := make([]string, 0, subSig.Params().Len()+1)
	if subSig.Recv() != nil {
		args = append(args, strconv.Itoa(s.typeRole(subSig.Recv().Type())))
	}
	for i := 0; i < subSig.Params().Len(); i++ {
		args = append(args, strconv.Itoa(s.typeRole(subSig.Params().At(i).Type())))
	}
	return fmt.Sprintf("⟨%d,[%s],%t⟩", sigID, strings.Join(args, ","), subSig.Results().Len() != 0)
}

func (s *serializer) resolveCallTarget(call *ast.CallExpr) callTarget {
	s.visited[call] = true
	if len(call.Args) == 0 {
		if _, key, ok := s.prog.MatchOpaqueType(s.typeOf(call.Fun)); ok && key == (loader.OpaqueKey{Package: "context", Name: "CancelFunc"}) {
			return callTarget{
				internal: false,
				pkgPath:  "context",
				symbol:   "CancelFunc.Call",
				recvExpr: call.Fun,
			}
		}
	}
	baseFun := s.unwrapGenericExpr(call.Fun)
	callSig, _ := s.typeOf(call.Fun).(*types.Signature)
	switch fnExpr := baseFun.(type) {
	case *ast.Ident:
		fn, ok := s.info.Uses[fnExpr].(*types.Func)
		if !ok {
			s.abort(call, "unresolved function identifier")
		}
		if s.isInternalPkg(fn.Pkg()) {
			return callTarget{
				fn:       fn,
				callSig:  callSig,
				sigTerm:  s.resolveInternalFuncSigTerm(call, fn, fnExpr),
				internal: true,
			}
		}
		return callTarget{fn: fn, callSig: callSig, internal: false}
	case *ast.SelectorExpr:
		s.visited[fnExpr] = true
		if pkgID, ok := un(fnExpr.X).(*ast.Ident); ok {
			if _, ok := s.info.Uses[pkgID].(*types.PkgName); ok {
				fn, ok := s.info.Uses[fnExpr.Sel].(*types.Func)
				if !ok {
					s.abort(call, "unresolved selector call")
				}
				if s.isInternalPkg(fn.Pkg()) {
					return callTarget{
						fn:       fn,
						callSig:  callSig,
						sigTerm:  s.resolveInternalFuncSigTerm(call, fn, fnExpr.Sel),
						internal: true,
						pkgPath:  fn.Pkg().Path(),
						symbol:   fn.Name(),
					}
				}
				return callTarget{
					fn:       fn,
					callSig:  callSig,
					internal: false,
					pkgPath:  fn.Pkg().Path(),
					symbol:   fn.Name(),
				}
			}
		}
		sel := s.info.Selections[fnExpr]
		if sel == nil || sel.Kind() != types.MethodVal {
			s.abort(call, "unresolved method call")
		}
		fn := sel.Obj().(*types.Func)
		recvT := s.typeOf(fnExpr.X)
		if s.isInternalPkg(fn.Pkg()) {
			return callTarget{
				fn:       fn,
				callSig:  callSig,
				sigTerm:  s.resolveInternalMethodSigTerm(fnExpr.X, fn, recvT),
				internal: true,
				recvExpr: fnExpr.X,
			}
		}
		_, key, ok := s.prog.MatchOpaqueType(recvT)
		if !ok {
			s.abort(call, "undeclared external opaque method receiver")
		}
		return callTarget{
			fn:       fn,
			callSig:  callSig,
			internal: false,
			pkgPath:  key.Package,
			symbol:   key.Name + "." + fn.Name(),
			recvExpr: fnExpr.X,
		}
	default:
		s.abort(call, "indirect call is outside the subset")
		return callTarget{}
	}
}

func (s *serializer) collectClosureCaptures(lit *ast.FuncLit) []capturedVar {
	seen := make(map[types.Object]bool)
	var captures []capturedVar
	ast.Inspect(lit.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, ok := s.info.Uses[id].(*types.Var)
		if !ok || v.IsField() {
			return true
		}
		if v.Pos() >= lit.Pos() && v.Pos() < lit.End() {
			return true
		}
		if v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
			return true
		}
		if !seen[v] {
			seen[v] = true
			captures = append(captures, capturedVar{obj: v, pos: id.Pos()})
		}
		return true
	})
	return captures
}

func (s *serializer) encodeArgs(recv ast.Expr, args []ast.Expr) string {
	all := make([]ast.Expr, 0, len(args)+1)
	if recv != nil {
		all = append(all, recv)
	}
	all = append(all, args...)
	out := ".nil"
	for i := len(all) - 1; i >= 0; i-- {
		out = fmt.Sprintf("(.cons %s %d %s)", s.encodeArgExpr(all[i]), all[i].Pos(), out)
	}
	return out
}

func (s *serializer) encodeArgExpr(e ast.Expr) string {
	u := un(e)
	if lit, ok := u.(*ast.FuncLit); ok {
		s.visited[lit] = true
		s.visited[lit.Type] = true
		captures := s.collectClosureCaptures(lit)
		capTerms := make([]string, len(captures))
		argRoles := make([]string, 0, len(captures))
		for i, cv := range captures {
			capTerms[i] = fmt.Sprintf("(%s,%d)", s.encodeReg(cv.obj), cv.pos)
			argRoles = append(argRoles, strconv.Itoa(s.typeRole(s.objType(cv.obj))))
		}
		sig := s.typeOf(lit).(*types.Signature)
		for i := 0; i < sig.Params().Len(); i++ {
			argRoles = append(argRoles, strconv.Itoa(s.typeRole(sig.Params().At(i).Type())))
		}
		sigID := loader.ClosureSigID(lit.Pos(), s.monoKey)
		s.pendingClosures = append(s.pendingClosures, pendingClosure{
			lit:      lit,
			captures: captures,
			sigID:    sigID,
			pkg:      s.pkg,
			info:     s.info,
			typeEnv:  s.typeEnv,
			monoKey:  s.monoKey,
		})
		sigTerm := fmt.Sprintf("⟨%d,[%s],%t⟩", sigID, strings.Join(argRoles, ","), sig.Results().Len() != 0)
		return fmt.Sprintf("(.closureCallback [%s] %s)", strings.Join(capTerms, ","), sigTerm)
	}
	baseExpr := s.unwrapGenericExpr(u)
	switch n := baseExpr.(type) {
	case *ast.Ident:
		if fn, ok := s.info.Uses[n].(*types.Func); ok && s.isInternalPkg(fn.Pkg()) && fn.Type().(*types.Signature).Recv() == nil {
			s.visited[n] = true
			return fmt.Sprintf("(.funcRef %s)", s.resolveInternalFuncSigTerm(u, fn, n))
		}
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := s.info.Uses[pkgID].(*types.PkgName); ok {
				if fn, ok := s.info.Uses[n.Sel].(*types.Func); ok && s.isInternalPkg(fn.Pkg()) {
					s.visited[n] = true
					return fmt.Sprintf("(.funcRef %s)", s.resolveInternalFuncSigTerm(u, fn, n.Sel))
				}
			}
		}
		if sel := s.info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal {
			if fn, ok := sel.Obj().(*types.Func); ok && s.isInternalPkg(fn.Pkg()) {
				s.visited[n] = true
				recv := s.variable(n.X)
				return fmt.Sprintf("(.methodCallback %s %d %s)", s.encodeReg(recv), n.Pos(), s.resolveInternalMethodSigTerm(n.X, fn, s.objType(recv)))
			}
		}
	}
	return s.encodeExpr(e)
}

func (s *serializer) recordExternalBoundary(t callTarget) int {
	key := loader.BoundaryKey{Package: t.pkgPath, Symbol: t.symbol}
	if b, ok := s.prog.ExplicitBoundaries[key]; ok {
		s.usedBoundaries[key] = b
		return b.ID
	}
	sig := t.callSig
	if sig == nil && t.fn != nil {
		sig, _ = t.fn.Type().(*types.Signature)
	}
	if sig == nil {
		return loader.BoundaryID(t.pkgPath, t.symbol)
	}
	var modes []loader.ArgMode
	if t.recvExpr != nil {
		if !s.isDataType(s.typeOf(t.recvExpr)) {
			return loader.BoundaryID(t.pkgPath, t.symbol)
		}
		modes = append(modes, loader.ArgData)
	} else if sig.Recv() != nil {
		if !s.isDataType(sig.Recv().Type()) {
			return loader.BoundaryID(t.pkgPath, t.symbol)
		}
		modes = append(modes, loader.ArgData)
	}
	nParams := sig.Params().Len()
	for i := 0; i < nParams; i++ {
		pt := types.Unalias(sig.Params().At(i).Type())
		if sig.Variadic() && i == nParams-1 {
			if sl, ok := pt.(*types.Slice); ok {
				pt = types.Unalias(sl.Elem())
			}
		}
		if !isAnyInterface(pt) && !s.isDataType(pt) {
			return loader.BoundaryID(t.pkgPath, t.symbol)
		}
		modes = append(modes, loader.ArgData)
	}
	var rets []loader.RetMode
	for i := 0; i < sig.Results().Len(); i++ {
		rt := sig.Results().At(i).Type()
		if isErrorType(rt) {
			rets = append(rets, loader.RetError)
		} else if s.isDataType(rt) {
			rets = append(rets, loader.RetData)
		} else {
			return loader.BoundaryID(t.pkgPath, t.symbol)
		}
	}
	b := loader.Boundary{
		ID:         loader.BoundaryID(t.pkgPath, t.symbol),
		Package:    t.pkgPath,
		Symbol:     t.symbol,
		Args:       modes,
		Variadic:   sig.Variadic(),
		Returns:    rets,
		AllowSpawn: false,
		Source:     "inferred",
	}
	s.usedBoundaries[key] = b
	return b.ID
}

func (s *serializer) isDataType(t types.Type) bool {
	if isErrorType(t) {
		return true
	}
	if ot, _, ok := s.prog.MatchOpaqueType(t); ok {
		return ot.Mode == loader.OpaqueValue
	}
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
		if basic(x.Underlying()) {
			return true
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

func (s *serializer) encodeCallStmt(call *ast.CallExpr, spawn, deferred bool) string {
	t := s.resolveCallTarget(call)
	args := s.encodeArgs(t.recvExpr, call.Args)
	if t.internal {
		if deferred {
			return fmt.Sprintf("(.deferCall %s %s)", t.sigTerm, args)
		}
		if spawn {
			return fmt.Sprintf("(.goCall %s %s)", t.sigTerm, args)
		}
		return fmt.Sprintf("(.callStmt %s %s)", t.sigTerm, args)
	}
	bid := s.recordExternalBoundary(t)
	if deferred {
		return fmt.Sprintf("(.deferExtCall %d %s)", bid, args)
	}
	if spawn {
		return fmt.Sprintf("(.goExtCall %d %s)", bid, args)
	}
	return fmt.Sprintf("(.extCallStmt %d %s)", bid, args)
}

func (s *serializer) encodeMultiRhs(e ast.Expr) string {
	e = un(e)
	s.visited[e] = true
	switch n := e.(type) {
	case *ast.IndexExpr:
		m := s.variable(n.X)
		mt := types.Unalias(s.objType(m)).(*types.Map)
		return fmt.Sprintf("(.mapLookupOk %s %s %s)", s.encodeReg(m), s.keyTag(mt.Key()), s.encodeExpr(n.Index))
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := s.variable(n.X)
			if ct, ok := types.Unalias(s.objType(ch)).(*types.Chan); ok && s.typeRole(ct.Elem()) == 1 {
				return fmt.Sprintf("(.recvMoveOk %s)", s.encodeReg(ch))
			}
			return fmt.Sprintf("(.recvOk %s)", s.encodeReg(ch))
		}
	case *ast.CallExpr:
		t := s.resolveCallTarget(n)
		args := s.encodeArgs(t.recvExpr, n.Args)
		if t.internal {
			return fmt.Sprintf("(.call %s %s)", t.sigTerm, args)
		}
		bid := s.recordExternalBoundary(t)
		return fmt.Sprintf("(.extCall %d %s)", bid, args)
	}
	s.abort(e, "unsupported multi-value right-hand side")
	return ""
}

func (s *serializer) isErrorMethodCall(call *ast.CallExpr) (types.Object, bool) {
	sel, ok := un(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Error" || len(call.Args) != 0 {
		return nil, false
	}
	if !isErrorType(s.typeOf(sel.X)) {
		return nil, false
	}
	id, ok := un(sel.X).(*ast.Ident)
	if !ok {
		return nil, false
	}
	v, ok := s.info.Uses[id].(*types.Var)
	if !ok || v.IsField() {
		return nil, false
	}
	return v, true
}

func (s *serializer) encodeRhs(e ast.Expr) string {
	e = un(e)
	s.visited[e] = true
	switch n := e.(type) {
	case *ast.CallExpr:
		if s.info.Types[n.Fun].IsType() {
			s.markVisited(n.Fun)
			dstType := s.typeOf(n)
			srcType := s.typeOf(n.Args[0])
			if isByteSliceType(dstType) && isStringType(srcType) {
				return fmt.Sprintf("(.bytesFromString %s)", s.encodeExpr(n.Args[0]))
			}
			if isStringType(dstType) && isByteSliceType(srcType) {
				src := s.variable(n.Args[0])
				return fmt.Sprintf("(.stringFromBytes %s %d)", s.encodeReg(src), n.Args[0].Pos())
			}
			return fmt.Sprintf("(.pure %s)", s.encodeExpr(n))
		}
		if _, ok := s.isErrorMethodCall(n); ok {
			return fmt.Sprintf("(.pure %s)", s.encodeExpr(n))
		}
		switch s.builtinName(n) {
		case "new":
			return ".allocNew"
		case "make":
			if len(n.Args) == 2 && s.info.Types[un(n.Args[1])].Value == nil {
				return fmt.Sprintf("(.allocMake %s)", s.encodeExpr(n.Args[1]))
			}
			return "(.allocMake .structNil)"
		case "append":
			src := s.variable(n.Args[0])
			elems := s.encodeExprList(n.Args[1:])
			return fmt.Sprintf("(.append %s %s)", s.encodeReg(src), elems)
		case "copy":
			dstSlice := s.variable(n.Args[0])
			return fmt.Sprintf("(.copySlice %s %d %s %d)", s.encodeReg(dstSlice), n.Args[0].Pos(), s.encodeExpr(n.Args[1]), n.Args[1].Pos())
		case "len", "cap", "min", "max":
			return fmt.Sprintf("(.pure %s)", s.encodeExpr(n))
		default:
			t := s.resolveCallTarget(n)
			args := s.encodeArgs(t.recvExpr, n.Args)
			if t.internal {
				return fmt.Sprintf("(.call %s %s)", t.sigTerm, args)
			}
			bid := s.recordExternalBoundary(t)
			return fmt.Sprintf("(.extCall %d %s)", bid, args)
		}
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := s.variable(n.X)
			if ct, ok := types.Unalias(s.objType(ch)).(*types.Chan); ok && s.typeRole(ct.Elem()) == 1 {
				return fmt.Sprintf("(.recvMove %s)", s.encodeReg(ch))
			}
			return fmt.Sprintf("(.recv %s)", s.encodeReg(ch))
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
		case *types.Nil:
			return ".nilErr"
		case *types.Const:
			return ".constVal"
		case *types.Var:
			return fmt.Sprintf("(.varRead %s)", s.encodeReg(obj))
		default:
			s.abort(n, "unsupported identifier in expression")
		}
	case *ast.BasicLit:
		if n.Kind == token.INT {
			if n.Value == "0" {
				return ".zeroLit"
			}
			if n.Value == "1" {
				return ".oneLit"
			}
		}
		return ".constVal"
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			lit, ok := un(n.X).(*ast.CompositeLit)
			if !ok {
				s.abort(n, "unsupported address-of expression")
			}
			oc, _, _, ok := s.prog.MatchOpaqueConstructor(s.typeOf(n))
			if !ok {
				s.abort(n, "undeclared opaque constructor")
			}
			return s.encodeOpaqueConstructor(n, lit, oc)
		}
		return fmt.Sprintf("(.unary %s)", s.encodeExpr(n.X))
	case *ast.BinaryExpr:
		op := ".other"
		switch n.Op {
		case token.QUO:
			if isFloatType(s.typeOf(n.X)) {
				op = ".other"
			} else {
				op = s.encodeDivOp(n.Y)
			}
		case token.REM:
			op = s.encodeDivOp(n.Y)
		case token.SHL, token.SHR:
			if isUnsignedType(s.typeOf(n.Y)) {
				op = ".other"
			} else {
				v := s.info.Types[n.Y].Value
				if v != nil && v.Kind() == constant.Int && constant.Sign(v) >= 0 {
					op = ".other"
				} else {
					op = ".divUnchecked"
				}
			}
		case token.LEQ:
			op = ".leq"
		case token.LSS:
			op = ".lss"
		case token.GEQ:
			op = ".geq"
		case token.GTR:
			op = ".gtr"
		case token.EQL:
			op = ".eql"
		case token.NEQ:
			op = ".neq"
		case token.LAND:
			op = ".land"
		}
		return fmt.Sprintf("(.binary %s %s %s)", op, s.encodeExpr(n.X), s.encodeExpr(n.Y))
	case *ast.CallExpr:
		if s.info.Types[n.Fun].IsType() {
			ast.Inspect(n.Fun, func(x ast.Node) bool {
				if x != nil {
					s.visited[x] = true
				}
				return true
			})
			return fmt.Sprintf("(.convert %s)", s.encodeExpr(n.Args[0]))
		}
		if errVar, ok := s.isErrorMethodCall(n); ok {
			sel := un(n.Fun).(*ast.SelectorExpr)
			s.visited[sel] = true
			return fmt.Sprintf("(.errMsg %s)", s.encodeReg(errVar))
		}
		switch s.builtinName(n) {
		case "new":
			return fmt.Sprintf("(.allocExpr .structNil %d)", s.typeRole(s.typeOf(n)))
		case "make":
			argExpr := ".structNil"
			if len(n.Args) == 2 && s.info.Types[un(n.Args[1])].Value == nil {
				argExpr = s.encodeExpr(n.Args[1])
			}
			return fmt.Sprintf("(.allocExpr %s %d)", argExpr, s.typeRole(s.typeOf(n)))
		case "len":
			return fmt.Sprintf("(.lenOf %s)", s.encodeReg(s.variable(n.Args[0])))
		case "cap":
			return fmt.Sprintf("(.capOf %s)", s.encodeReg(s.variable(n.Args[0])))
		case "min", "max":
			return s.encodeExprList(n.Args)
		default:
			t := s.resolveCallTarget(n)
			args := s.encodeArgs(t.recvExpr, n.Args)
			retRole := s.typeRole(s.typeOf(n))
			if t.internal {
				return fmt.Sprintf("(.callExpr %s %s %d)", t.sigTerm, args, retRole)
			}
			bid := s.recordExternalBoundary(t)
			return fmt.Sprintf("(.extCallExpr %d %s %d)", bid, args, retRole)
		}
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if pkgName, ok := s.info.Uses[pkgID].(*types.PkgName); ok {
				switch obj := s.info.Uses[n.Sel].(type) {
				case *types.Const:
					return ".constVal"
				case *types.Var:
					if b, ok := s.prog.MatchReadOnlyGlobal(pkgName.Imported().Path(), obj.Name()); ok {
						key := loader.BoundaryKey{Package: b.Package, Symbol: b.Symbol}
						s.usedBoundaries[key] = b
						return fmt.Sprintf("(.extCallExpr %d .nil %d)", b.ID, s.typeRole(s.typeOf(n)))
					}
					s.abort(n, "non-constant package selector in expression")
				default:
					s.abort(n, "non-constant package selector in expression")
				}
			}
		}
		if of, _, _, ok := s.prog.MatchOpaqueField(s.typeOf(n.X), n.Sel.Name); ok {
			key := loader.BoundaryKey{Package: of.Boundary.Package, Symbol: of.Boundary.Symbol}
			s.usedBoundaries[key] = of.Boundary
			args := fmt.Sprintf("(.cons %s %d .nil)", s.encodeExpr(n.X), n.X.Pos())
			return fmt.Sprintf("(.extCallExpr %d %s %d)", of.Boundary.ID, args, s.typeRole(s.typeOf(n)))
		}
		if base, role, ok := s.isStructFieldHandle(n); ok {
			return fmt.Sprintf("(.fieldHandle %s %d %d)", s.encodeReg(base), n.Pos(), role)
		}
		return s.encodeReadAccess(n, nil)
	case *ast.StarExpr, *ast.IndexExpr:
		return s.encodeReadAccess(n, nil)
	case *ast.CompositeLit:
		if n.Type != nil {
			s.markVisited(n.Type)
		}
		litType := types.Unalias(s.typeOf(n))
		switch litType.(type) {
		case *types.Slice:
			elems := ".nil"
			for i := len(n.Elts) - 1; i >= 0; i-- {
				elems = fmt.Sprintf("(.cons %s %d %s)", s.encodeExpr(n.Elts[i]), n.Elts[i].Pos(), elems)
			}
			return fmt.Sprintf("(.sliceLit %s)", elems)
		case *types.Map:
			entries := ".nil"
			for i := len(n.Elts) - 1; i >= 0; i-- {
				kv, ok := n.Elts[i].(*ast.KeyValueExpr)
				if !ok {
					s.abort(n.Elts[i], "expected key: value in map literal")
				}
				entries = fmt.Sprintf("(.cons %s %d %s)", s.encodeExpr(kv.Value), kv.Value.Pos(), entries)
				entries = fmt.Sprintf("(.cons %s %d %s)", s.encodeExpr(kv.Key), kv.Key.Pos(), entries)
			}
			return fmt.Sprintf("(.mapLit %s)", entries)
		default:
			fields := ".nil"
			for i := len(n.Elts) - 1; i >= 0; i-- {
				kv, ok := n.Elts[i].(*ast.KeyValueExpr)
				if !ok {
					s.abort(n.Elts[i], "expected keyed struct literal field")
				}
				fields = fmt.Sprintf("(.cons %s %d %s)", s.encodeExpr(kv.Value), kv.Value.Pos(), fields)
			}
			return fmt.Sprintf("(.structLit %d %s)", s.typeRole(litType), fields)
		}
	default:
		s.abort(e, "unsupported expression")
	}
	return ""
}

func (s *serializer) encodeDivOp(y ast.Expr) string {
	v := s.info.Types[y].Value
	if v != nil && v.Kind() == constant.Int && constant.Sign(v) != 0 {
		return ".divNonZero"
	}
	if id, ok := un(y).(*ast.Ident); ok {
		if vr, ok := s.info.Uses[id].(*types.Var); ok && !vr.IsField() {
			return ".divVar"
		}
	}
	return ".divUnchecked"
}

func (s *serializer) encodeOpaqueConstructor(n *ast.UnaryExpr, lit *ast.CompositeLit, oc loader.OpaqueConstructor) string {
	s.visited[lit] = true
	if lit.Type != nil {
		s.markVisited(lit.Type)
	}
	provided := make(map[string]ast.Expr, len(lit.Elts))
	providedSet := make(map[string]bool, len(lit.Elts))
	for _, elt := range lit.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			s.abort(elt, "expected keyed field in opaque constructor")
		}
		if keyID, ok := kv.Key.(*ast.Ident); ok {
			provided[keyID.Name] = kv.Value
			providedSet[keyID.Name] = true
		}
	}
	resolved, activeFields := oc.ResolveBoundary(providedSet)
	encoded := make([]string, len(activeFields))
	positions := make([]token.Pos, len(activeFields))
	for i, f := range activeFields {
		if val, ok := provided[f.Name]; ok {
			encoded[i] = s.encodeArgExpr(val)
			positions[i] = val.Pos()
		} else {
			encoded[i] = ".constVal"
		}
	}
	args := ".nil"
	for i := len(activeFields) - 1; i >= 0; i-- {
		args = fmt.Sprintf("(.cons %s %d %s)", encoded[i], positions[i], args)
	}
	key := loader.BoundaryKey{Package: resolved.Package, Symbol: resolved.Symbol}
	s.usedBoundaries[key] = resolved
	return fmt.Sprintf("(.extCallExpr %d %s %d)", resolved.ID, args, s.typeRole(s.typeOf(n)))
}

func (s *serializer) encodeReadAccess(e ast.Expr, path []bool) string {
	e = un(e)
	s.visited[e] = true
	switch n := e.(type) {
	case *ast.Ident:
		return fmt.Sprintf("(.fieldRead %s %s)", s.encodeReg(s.variable(n)), encodePath(path))
	case *ast.SelectorExpr:
		sel := s.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
			s.abort(n, "invalid field selector")
		}
		if sel.Indirect() {
			p := s.variable(n.X)
			pt := types.Unalias(s.objType(p)).(*types.Pointer)
			st := types.Unalias(pt.Elem()).Underlying().(*types.Struct)
			return fmt.Sprintf("(.deref %s %s)", s.encodeReg(p), encodePath(append(fieldPath(st, sel.Index()[0]), path...)))
		}
		st := types.Unalias(s.typeOf(n.X)).Underlying().(*types.Struct)
		return s.encodeReadAccess(n.X, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		return fmt.Sprintf("(.deref %s %s)", s.encodeReg(s.variable(n.X)), encodePath(path))
	case *ast.IndexExpr:
		a := s.variable(n.X)
		at := s.objType(a)
		if m, ok := types.Unalias(at).(*types.Map); ok {
			return fmt.Sprintf("(.mapLookup %s %s %s %s)", s.encodeReg(a), s.keyTag(m.Key()), s.encodeExpr(n.Index), encodePath(path))
		}
		if v := s.info.Types[n.Index].Value; v != nil {
			j, exact := constant.Int64Val(constant.ToInt(v))
			if !exact || j < 0 {
				s.abort(n.Index, "invalid constant index")
			}
			_ = s.encodeExpr(n.Index)
			if _, isArr := types.Unalias(at).(*types.Array); !isArr && j == 0 && zeroLit(n.Index) {
				return fmt.Sprintf("(.indexZero %s %s)", s.encodeReg(a), encodePath(path))
			}
			return fmt.Sprintf("(.indexConst %s %d %s)", s.encodeReg(a), j, encodePath(path))
		}
		i := s.variable(n.Index)
		return fmt.Sprintf("(.indexVar %s %s %s)", s.encodeReg(a), s.encodeReg(i), encodePath(path))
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
		return fmt.Sprintf("(.varField %s %s)", s.encodeReg(s.variable(n)), encodePath(path))
	case *ast.SelectorExpr:
		sel := s.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
			s.abort(n, "invalid assignment selector")
		}
		if sel.Indirect() {
			p := s.variable(n.X)
			pt := types.Unalias(s.objType(p)).(*types.Pointer)
			st := types.Unalias(pt.Elem()).Underlying().(*types.Struct)
			return fmt.Sprintf("(.deref %s %s)", s.encodeReg(p), encodePath(append(fieldPath(st, sel.Index()[0]), path...)))
		}
		st := types.Unalias(s.typeOf(n.X)).Underlying().(*types.Struct)
		return s.encodeLVal(n.X, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		return fmt.Sprintf("(.deref %s %s)", s.encodeReg(s.variable(n.X)), encodePath(path))
	case *ast.IndexExpr:
		a := s.variable(n.X)
		at := s.objType(a)
		if m, ok := types.Unalias(at).(*types.Map); ok {
			return fmt.Sprintf("(.mapEntry %s %s %s %s)", s.encodeReg(a), s.keyTag(m.Key()), s.encodeExpr(n.Index), encodePath(path))
		}
		if v := s.info.Types[n.Index].Value; v != nil {
			j, exact := constant.Int64Val(constant.ToInt(v))
			if !exact || j < 0 {
				s.abort(n.Index, "invalid constant index")
			}
			_ = s.encodeExpr(n.Index)
			if _, isArr := types.Unalias(at).(*types.Array); !isArr && j == 0 && zeroLit(n.Index) {
				return fmt.Sprintf("(.indexZero %s %s)", s.encodeReg(a), encodePath(path))
			}
			return fmt.Sprintf("(.indexConst %s %d %s)", s.encodeReg(a), j, encodePath(path))
		}
		i := s.variable(n.Index)
		return fmt.Sprintf("(.indexVar %s %s %s)", s.encodeReg(a), s.encodeReg(i), encodePath(path))
	default:
		s.abort(e, "invalid assignment lvalue")
		return ""
	}
}

func encodeArgMode(m loader.ArgMode) string {
	switch m {
	case loader.ArgData:
		return ".data"
	case loader.ArgRead:
		return ".read"
	case loader.ArgBorrow:
		return ".borrow"
	case loader.ArgMove:
		return ".move"
	case loader.ArgChannel:
		return ".channel"
	case loader.ArgShared:
		return ".shared"
	case loader.ArgCallback:
		return ".callback"
	default:
		panic("invalid arg mode: " + string(m))
	}
}

func encodeRetMode(m loader.RetMode) string {
	switch m {
	case loader.RetNone:
		return ".none"
	case loader.RetData:
		return ".data"
	case loader.RetError:
		return ".errVal"
	case loader.RetFreshHandle:
		return ".freshHandle"
	case loader.RetFreshChannel:
		return ".freshChannel"
	case loader.RetFreshShared:
		return ".freshShared"
	case loader.RetFallibleHandle:
		return ".fallibleHandle"
	case loader.RetFallibleChannel:
		return ".fallibleChannel"
	case loader.RetFallibleShared:
		return ".fallibleShared"
	default:
		panic("invalid ret mode: " + string(m))
	}
}

func (s *serializer) encodeBoundaries() []string {
	list := make([]loader.Boundary, 0, len(s.usedBoundaries))
	for _, b := range s.usedBoundaries {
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
		rets := make([]string, len(b.Returns))
		for j, r := range b.Returns {
			rets[j] = encodeRetMode(r)
		}
		out[i] = fmt.Sprintf("⟨%d,[%s],%t,[%s],%t⟩",
			b.ID, strings.Join(modes, ","), b.Variadic, strings.Join(rets, ","), b.AllowSpawn)
	}
	return out
}
