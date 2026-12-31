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
		return strconv.Itoa(100 + int(n.Obj().Pos()))
	}
	return strconv.Itoa(int(u.(*types.Basic).Kind()))
}

func tag(t types.Type) string { return strconv.Itoa(int(types.Unalias(t).(*types.Basic).Kind())) }

func (s *serializer) dataShape(t types.Type) string {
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
			return fmt.Sprintf("(.atom %d)", 100+int(x.Obj().Pos()))
		}
		st := x.Underlying().(*types.Struct)
		fields := s.dataShape(st.Field(st.NumFields() - 1).Type())
		for i := st.NumFields() - 2; i >= 0; i-- {
			fields = "(.pair " + s.dataShape(st.Field(i).Type()) + " " + fields + ")"
		}
		return fmt.Sprintf("(.pair (.atom %d) %s)", 100+int(x.Obj().Pos()), fields)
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
		return ".cell", s.dataShape(x.Elem())
	case *types.Slice:
		return ".buffer", s.dataShape(x.Elem())
	case *types.Array:
		return fmt.Sprintf("(.array %d)", x.Len()), s.dataShape(x.Elem())
	case *types.Chan:
		return ".channel", s.dataShape(x.Elem())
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
	}
	return ".local", s.dataShape(t)
}

func (s *serializer) encodeReg(v types.Object) string {
	kind, elem := s.shape(v.Type())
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
	if isErrorType(t) {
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
	switch types.Unalias(t).(type) {
	case *types.Chan:
		return 2
	case *types.Signature:
		return 3
	case *types.Pointer, *types.Slice, *types.Map:
		return 1
	default:
		return 0
	}
}

func (s *serializer) encodeSignature(fn *types.Func) string {
	sig := fn.Type().(*types.Signature)
	args := make([]string, 0, sig.Params().Len()+1)
	if sig.Recv() != nil {
		args = append(args, strconv.Itoa(s.typeRole(sig.Recv().Type())))
	}
	for i := 0; i < sig.Params().Len(); i++ {
		args = append(args, strconv.Itoa(s.typeRole(sig.Params().At(i).Type())))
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

func (s *serializer) encodeExprList(exprs []ast.Expr) string {
	out := ".structNil"
	for i := len(exprs) - 1; i >= 0; i-- {
		out = fmt.Sprintf("(.structCons %s %s)", s.encodeExpr(exprs[i]), out)
	}
	return out
}

func (s *serializer) encodeFunc(n *ast.FuncDecl) string {
	fn := s.info.Defs[n.Name].(*types.Func)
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
	return fmt.Sprintf("⟨%s,[%s],%s⟩", s.encodeSignature(fn), strings.Join(params, ","), body)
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
	if !ok || cmp.Op != token.LSS {
		return nil, nil, false
	}
	id, ok := un(cmp.X).(*ast.Ident)
	if !ok {
		return nil, nil, false
	}
	iObj, ok := s.info.Uses[id].(*types.Var)
	if !ok || iObj.Type() != types.Typ[types.Int] {
		return nil, nil, false
	}
	lenCall, ok := un(cmp.Y).(*ast.CallExpr)
	if !ok || s.builtinName(lenCall) != "len" || len(lenCall.Args) != 1 {
		return nil, nil, false
	}
	baseID, ok := un(lenCall.Args[0]).(*ast.Ident)
	if !ok {
		return nil, nil, false
	}
	baseObj, ok := s.info.ObjectOf(baseID).(*types.Var)
	if !ok || baseObj.IsField() || !isSequence(baseObj.Type()) {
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
		val := s.encodeExpr(n.Value)
		return fmt.Sprintf("(.send %s %s)", s.encodeReg(ch), val)
	case *ast.ReturnStmt:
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
		if isIntegerType(s.info.TypeOf(n.X)) {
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
				val := s.encodeExpr(comm.Value)
				cases = fmt.Sprintf("(.selectSend %s %s %s %s)", s.encodeReg(ch), val, bodySeq, cases)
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
		mt := types.Unalias(m.Type()).(*types.Map)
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
		srcArg := fmt.Sprintf("⟨%s,%d⟩", s.encodeExpr(call.Args[1]), call.Args[1].Pos())
		return fmt.Sprintf("(.copyStmt %s %d %s)", s.encodeReg(dstSlice), call.Args[0].Pos(), srcArg), true
	}
	return "", false
}

type callTarget struct {
	fn       *types.Func
	internal bool
	pkgPath  string
	symbol   string
	recvExpr ast.Expr
}

func (s *serializer) resolveCallTarget(call *ast.CallExpr) callTarget {
	s.visited[call] = true
	switch fnExpr := un(call.Fun).(type) {
	case *ast.Ident:
		fn, ok := s.info.Uses[fnExpr].(*types.Func)
		if !ok {
			s.abort(call, "unresolved function identifier")
		}
		return callTarget{fn: fn, internal: s.isInternalPkg(fn.Pkg())}
	case *ast.SelectorExpr:
		s.visited[fnExpr] = true
		if pkgID, ok := un(fnExpr.X).(*ast.Ident); ok {
			if _, ok := s.info.Uses[pkgID].(*types.PkgName); ok {
				fn, ok := s.info.Uses[fnExpr.Sel].(*types.Func)
				if !ok {
					s.abort(call, "unresolved selector call")
				}
				return callTarget{
					fn:       fn,
					internal: s.isInternalPkg(fn.Pkg()),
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
		if s.isInternalPkg(fn.Pkg()) {
			return callTarget{fn: fn, internal: true, recvExpr: fnExpr.X}
		}
		_, key, ok := s.prog.MatchOpaqueType(s.info.TypeOf(fnExpr.X))
		if !ok {
			s.abort(call, "undeclared external opaque method receiver")
		}
		return callTarget{
			fn:       fn,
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

func (s *serializer) encodeArgs(recv ast.Expr, args []ast.Expr) string {
	all := make([]ast.Expr, 0, len(args)+1)
	if recv != nil {
		all = append(all, recv)
	}
	all = append(all, args...)
	out := make([]string, len(all))
	for i, arg := range all {
		out[i] = fmt.Sprintf("⟨%s,%d⟩", s.encodeArgExpr(arg), arg.Pos())
	}
	return "[" + strings.Join(out, ",") + "]"
}

func (s *serializer) encodeArgExpr(e ast.Expr) string {
	u := un(e)
	switch n := u.(type) {
	case *ast.Ident:
		if fn, ok := s.info.Uses[n].(*types.Func); ok && s.isInternalPkg(fn.Pkg()) && fn.Type().(*types.Signature).Recv() == nil {
			s.visited[n] = true
			return fmt.Sprintf("(.funcRef %s)", s.encodeSignature(fn))
		}
	case *ast.SelectorExpr:
		if pkgID, ok := un(n.X).(*ast.Ident); ok {
			if _, ok := s.info.Uses[pkgID].(*types.PkgName); ok {
				if fn, ok := s.info.Uses[n.Sel].(*types.Func); ok && s.isInternalPkg(fn.Pkg()) {
					s.visited[n] = true
					return fmt.Sprintf("(.funcRef %s)", s.encodeSignature(fn))
				}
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
	sig := t.fn.Type().(*types.Signature)
	var modes []loader.ArgMode
	if sig.Recv() != nil {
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
			return fmt.Sprintf("(.deferCall %s %s)", s.encodeSignature(t.fn), args)
		}
		if spawn {
			return fmt.Sprintf("(.goCall %s %s)", s.encodeSignature(t.fn), args)
		}
		return fmt.Sprintf("(.callStmt %s %s)", s.encodeSignature(t.fn), args)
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
		mt := types.Unalias(m.Type()).(*types.Map)
		return fmt.Sprintf("(.mapLookupOk %s %s %s)", s.encodeReg(m), s.keyTag(mt.Key()), s.encodeExpr(n.Index))
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := s.variable(n.X)
			return fmt.Sprintf("(.recvOk %s)", s.encodeReg(ch))
		}
	case *ast.CallExpr:
		t := s.resolveCallTarget(n)
		args := s.encodeArgs(t.recvExpr, n.Args)
		if t.internal {
			return fmt.Sprintf("(.call %s %s)", s.encodeSignature(t.fn), args)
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
	if !isErrorType(s.info.TypeOf(sel.X)) {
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
			ast.Inspect(n.Fun, func(x ast.Node) bool {
				if x != nil {
					s.visited[x] = true
				}
				return true
			})
			dstType := s.info.TypeOf(n)
			srcType := s.info.TypeOf(n.Args[0])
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
			srcArg := fmt.Sprintf("⟨%s,%d⟩", s.encodeExpr(n.Args[1]), n.Args[1].Pos())
			return fmt.Sprintf("(.copySlice %s %d %s)", s.encodeReg(dstSlice), n.Args[0].Pos(), srcArg)
		case "len", "cap", "min", "max":
			return fmt.Sprintf("(.pure %s)", s.encodeExpr(n))
		default:
			t := s.resolveCallTarget(n)
			args := s.encodeArgs(t.recvExpr, n.Args)
			if t.internal {
				return fmt.Sprintf("(.call %s %s)", s.encodeSignature(t.fn), args)
			}
			bid := s.recordExternalBoundary(t)
			return fmt.Sprintf("(.extCall %d %s)", bid, args)
		}
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			ch := s.variable(n.X)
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
		if n.Kind == token.INT && n.Value == "0" {
			return ".zeroLit"
		}
		return ".constVal"
	case *ast.UnaryExpr:
		return fmt.Sprintf("(.unary %s)", s.encodeExpr(n.X))
	case *ast.BinaryExpr:
		op := ".other"
		switch n.Op {
		case token.QUO:
			if isFloatType(s.info.TypeOf(n.X)) {
				op = ".other"
			} else {
				v := s.info.Types[n.Y].Value
				if v != nil && v.Kind() == constant.Int && constant.Sign(v) != 0 {
					op = ".divNonZero"
				} else {
					op = ".divUnchecked"
				}
			}
		case token.REM:
			v := s.info.Types[n.Y].Value
			if v != nil && v.Kind() == constant.Int && constant.Sign(v) != 0 {
				op = ".divNonZero"
			} else {
				op = ".divUnchecked"
			}
		case token.SHL, token.SHR:
			if isUnsignedType(s.info.TypeOf(n.Y)) {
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
		case "len":
			return fmt.Sprintf("(.lenOf %s)", s.encodeReg(s.variable(n.Args[0])))
		case "cap":
			return fmt.Sprintf("(.capOf %s)", s.encodeReg(s.variable(n.Args[0])))
		case "min", "max":
			return s.encodeExprList(n.Args)
		default:
			s.abort(n, "unsupported call in pure expression")
		}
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
		return fmt.Sprintf("(.fieldRead %s %s)", s.encodeReg(s.variable(n)), encodePath(path))
	case *ast.SelectorExpr:
		sel := s.info.Selections[n]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
			s.abort(n, "invalid field selector")
		}
		if sel.Indirect() {
			p := s.variable(n.X)
			pt := types.Unalias(p.Type()).(*types.Pointer)
			st := types.Unalias(pt.Elem()).Underlying().(*types.Struct)
			return fmt.Sprintf("(.deref %s %s)", s.encodeReg(p), encodePath(append(fieldPath(st, sel.Index()[0]), path...)))
		}
		st := types.Unalias(s.info.TypeOf(n.X)).Underlying().(*types.Struct)
		return s.encodeReadAccess(n.X, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		return fmt.Sprintf("(.deref %s %s)", s.encodeReg(s.variable(n.X)), encodePath(path))
	case *ast.IndexExpr:
		a := s.variable(n.X)
		if m, ok := types.Unalias(a.Type()).(*types.Map); ok {
			return fmt.Sprintf("(.mapLookup %s %s %s %s)", s.encodeReg(a), s.keyTag(m.Key()), s.encodeExpr(n.Index), encodePath(path))
		}
		if v := s.info.Types[n.Index].Value; v != nil {
			j, exact := constant.Int64Val(constant.ToInt(v))
			if !exact || j < 0 {
				s.abort(n.Index, "invalid constant index")
			}
			_ = s.encodeExpr(n.Index)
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
			pt := types.Unalias(p.Type()).(*types.Pointer)
			st := types.Unalias(pt.Elem()).Underlying().(*types.Struct)
			return fmt.Sprintf("(.deref %s %s)", s.encodeReg(p), encodePath(append(fieldPath(st, sel.Index()[0]), path...)))
		}
		st := types.Unalias(s.info.TypeOf(n.X)).Underlying().(*types.Struct)
		return s.encodeLVal(n.X, append(fieldPath(st, sel.Index()[0]), path...))
	case *ast.StarExpr:
		return fmt.Sprintf("(.deref %s %s)", s.encodeReg(s.variable(n.X)), encodePath(path))
	case *ast.IndexExpr:
		a := s.variable(n.X)
		if m, ok := types.Unalias(a.Type()).(*types.Map); ok {
			return fmt.Sprintf("(.mapEntry %s %s %s %s)", s.encodeReg(a), s.keyTag(m.Key()), s.encodeExpr(n.Index), encodePath(path))
		}
		if v := s.info.Types[n.Index].Value; v != nil {
			j, exact := constant.Int64Val(constant.ToInt(v))
			if !exact || j < 0 {
				s.abort(n.Index, "invalid constant index")
			}
			_ = s.encodeExpr(n.Index)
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
