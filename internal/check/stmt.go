package check

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
)

type pair struct{ index, base types.Object }

func (c *checker) killObj(v types.Object, site ast.Node) {
	if v == nil {
		return
	}
	if c.locked[v] {
		c.reject(site, "S17", "assignment to a protected loop counter")
	}
	for p := range c.facts {
		if p.index == v || p.base == v {
			delete(c.facts, p)
		}
	}
	delete(c.nonEmpty, v)
	delete(c.nonNilErrs, v)
	delete(c.nonZero, v)
	if len(c.pending) > 0 {
		kept := c.pending[:0]
		for _, pe := range c.pending {
			if pe.err != v && pe.handle != v {
				kept = append(kept, pe)
			}
		}
		c.pending = kept
	}
}

func (c *checker) kill(id *ast.Ident) types.Object {
	v := c.info.ObjectOf(id)
	c.killObj(v, id)
	return v
}

func clonePending(in []pendingEntry) []pendingEntry {
	if len(in) == 0 {
		return nil
	}
	out := make([]pendingEntry, len(in))
	copy(out, in)
	return out
}

func (c *checker) activateFor(errObj types.Object) {
	if errObj == nil || len(c.pending) == 0 {
		return
	}
	var kept []pendingEntry
	for _, pe := range c.pending {
		if pe.err == errObj {
			c.fresh(pe.handle)
		} else {
			kept = append(kept, pe)
		}
	}
	c.pending = kept
}

func (c *checker) keepUnmodified(saved []pendingEntry, s1, s2 ast.Stmt) []pendingEntry {
	if len(saved) == 0 {
		return nil
	}
	var out []pendingEntry
	for _, pe := range saved {
		if c.noWriteTo(pe.err, s1) && c.noWriteTo(pe.err, s2) &&
			c.noWriteTo(pe.handle, s1) && c.noWriteTo(pe.handle, s2) {
			out = append(out, pe)
		}
	}
	return out
}

func (c *checker) noWriteTo(target types.Object, s ast.Stmt) bool {
	if s == nil {
		return true
	}
	ok := true
	ast.Inspect(s, func(n ast.Node) bool {
		if !ok || n == nil {
			return false
		}
		switch x := n.(type) {
		case *ast.ValueSpec:
			for _, id := range x.Names {
				if c.info.ObjectOf(id) == target {
					ok = false
					return false
				}
			}
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if id := baseVarIdent(lhs); id != nil && c.info.ObjectOf(id) == target {
					ok = false
					return false
				}
			}
		case *ast.IncDecStmt:
			if id := baseVarIdent(x.X); id != nil && c.info.ObjectOf(id) == target {
				ok = false
				return false
			}
		case *ast.RangeStmt:
			if id, isID := un(x.Key).(*ast.Ident); isID && c.info.ObjectOf(id) == target {
				ok = false
				return false
			}
			if id, isID := un(x.Value).(*ast.Ident); isID && c.info.ObjectOf(id) == target {
				ok = false
				return false
			}
		case *ast.SendStmt:
			if id, isID := un(x.Value).(*ast.Ident); isID && c.info.ObjectOf(id) == target {
				ok = false
				return false
			}
		}
		return true
	})
	return ok
}

func baseVarIdent(e ast.Expr) *ast.Ident {
	switch x := un(e).(type) {
	case *ast.Ident:
		return x
	case *ast.SelectorExpr:
		return baseVarIdent(x.X)
	}
	return nil
}

func alwaysReturns(s ast.Stmt) bool {
	switch x := s.(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BlockStmt:
		for _, st := range x.List {
			if alwaysReturns(st) {
				return true
			}
		}
		return false
	case *ast.IfStmt:
		return x.Else != nil && alwaysReturns(x.Body) && alwaysReturns(x.Else)
	default:
		return false
	}
}

func (c *checker) recognizeErrCmp(e ast.Expr, op token.Token) (types.Object, bool) {
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok || cmp.Op != op {
		return nil, false
	}
	checkPair := func(a, b ast.Expr) (types.Object, bool) {
		id, ok := un(a).(*ast.Ident)
		if !ok {
			return nil, false
		}
		v, ok := c.info.Uses[id].(*types.Var)
		if !ok || v.IsField() || !isErrorType(c.objType(v)) {
			return nil, false
		}
		nilID, ok := un(b).(*ast.Ident)
		if !ok {
			return nil, false
		}
		if _, ok := c.info.Uses[nilID].(*types.Nil); !ok {
			return nil, false
		}
		return v, true
	}
	if v, ok := checkPair(cmp.X, cmp.Y); ok {
		return v, true
	}
	return checkPair(cmp.Y, cmp.X)
}

func (c *checker) stmts(body *ast.BlockStmt) {
	for _, s := range body.List {
		c.statement(s)
	}
}

func isCompoundToken(tok token.Token) bool {
	switch tok {
	case token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN,
		token.AND_ASSIGN, token.OR_ASSIGN, token.XOR_ASSIGN, token.SHL_ASSIGN, token.SHR_ASSIGN, token.AND_NOT_ASSIGN:
		return true
	}
	return false
}

func (c *checker) checkCompoundOp(tok token.Token, lhs, rhs ast.Expr) {
	switch tok {
	case token.QUO_ASSIGN:
		if !isFloatType(c.typeOf(lhs)) {
			v := c.info.Types[rhs].Value
			if v == nil || v.Kind() != constant.Int || constant.Sign(v) == 0 {
				c.reject(rhs, "S09", "integer divisor must be a nonzero integer constant")
			}
		}
	case token.REM_ASSIGN:
		v := c.info.Types[rhs].Value
		if v == nil || v.Kind() != constant.Int || constant.Sign(v) == 0 {
			c.reject(rhs, "S09", "divisor must be a nonzero integer constant")
		}
	case token.SHL_ASSIGN, token.SHR_ASSIGN:
		if !isUnsignedType(c.typeOf(rhs)) {
			v := c.info.Types[rhs].Value
			if v == nil || v.Kind() != constant.Int || constant.Sign(v) < 0 {
				c.reject(rhs, "S09", "shift count must be unsigned or a non-negative integer constant")
			}
		}
	}
}

func (c *checker) statement(s ast.Stmt) {
	c.visited[s] = true
	switch n := s.(type) {
	case *ast.BlockStmt:
		c.stmts(n)
	case *ast.DeclStmt:
		decl, ok := n.Decl.(*ast.GenDecl)
		if !ok || decl.Tok != token.VAR || decl.Lparen.IsValid() || len(decl.Specs) != 1 {
			c.reject(n, "S13", "one local var per declaration")
		}
		v := decl.Specs[0].(*ast.ValueSpec)
		if len(v.Names) != 1 || len(v.Values) > 1 || (v.Type == nil && len(v.Values) == 0) {
			c.reject(n, "S13", "expected var name Type or var name = expression")
		}
		id := v.Names[0]
		c.name(id)
		obj := c.info.Defs[id]
		if len(v.Values) == 0 {
			c.typeExpr(v.Type, data)
			c.fresh(obj)
		} else {
			if v.Type != nil {
				c.typeExpr(v.Type, anyType)
			} else if !c.isVerifiedType(c.objType(obj)) {
				c.reject(v, "S05", "inferred local variable type is outside the subset")
			}
			c.rhs(v.Values[0], obj)
		}
		c.killObj(obj, id)
	case *ast.AssignStmt:
		if isCompoundToken(n.Tok) {
			if len(n.Lhs) != 1 || len(n.Rhs) != 1 {
				c.reject(n, "S13", "compound assignment expects one target and one expression")
			}
			c.checkCompoundOp(n.Tok, n.Lhs[0], n.Rhs[0])
			if id, ok := un(n.Lhs[0]).(*ast.Ident); ok {
				v := c.variable(id)
				vt := c.objType(v)
				if c.handle(vt) {
					c.reject(id, "S13", "compound assignment requires non-handle data")
				}
				c.expr(n.Rhs[0])
				if !isSequence(vt) {
					c.touch(v, ".direct", nil, false)
				}
				c.fresh(v)
				c.kill(id)
				return
			}
			c.expr(n.Rhs[0])
			c.access(n.Lhs[0], true, nil)
			return
		}
		if n.Tok != token.DEFINE && n.Tok != token.ASSIGN {
			c.reject(n, "S13", "unsupported assignment operator")
		}
		if len(n.Lhs) > 1 {
			c.multiAssign(n)
			return
		}
		if len(n.Rhs) != 1 {
			c.reject(n, "S13", "expected a single right-hand side")
		}
		if id, ok := un(n.Lhs[0]).(*ast.Ident); ok {
			if id.Name == "_" {
				c.reject(id, "S04", "blank identifier is only allowed in multi-value assignment or range")
			}
			if n.Tok == token.DEFINE {
				c.name(id)
			}
			obj := c.variable(id)
			objT := c.objType(obj)
			if !c.isVerifiedType(objT) {
				c.reject(id, "S05", "variable type is outside the verified grammar")
			}
			if ot, key, ok := c.prog.MatchOpaqueType(objT); ok {
				c.validateOpaqueTypeArgs(id, objT)
				c.usedOpaques[key] = ot
			}
			c.rhs(n.Rhs[0], obj)
			c.kill(id)
		} else {
			if n.Tok != token.ASSIGN {
				c.reject(n, "S13", "declarations require an identifier")
			}
			if base, fieldType, ok := c.isFieldHandleWrite(n.Lhs[0]); ok {
				c.visited[un(n.Lhs[0])] = true
				c.requireReady(base, n.Lhs[0])
				c.exprExpect(n.Rhs[0], fieldType)
				c.emitArgTransfer(n.Rhs[0], false, true)
				c.aliasTemp(base, n.Lhs[0].Pos())
				return
			}
			c.expr(n.Rhs[0])
			c.access(n.Lhs[0], true, nil)
		}
	case *ast.IncDecStmt:
		if id, ok := un(n.X).(*ast.Ident); ok {
			v := c.variable(id)
			vt := c.objType(v)
			if c.handle(vt) || isSequence(vt) {
				c.reject(id, "S13", "only scalar numeric variables can be incremented")
			}
			c.fresh(c.kill(id))
			return
		}
		c.access(n.X, true, nil)
	case *ast.ExprStmt:
		call, ok := un(n.X).(*ast.CallExpr)
		if !ok {
			c.reject(n, "S13", "expected a direct call statement")
		}
		if c.stmtBuiltin(call) {
			return
		}
		c.invoke(call, false, false, nil)
	case *ast.GoStmt:
		c.invoke(n.Call, true, false, nil)
	case *ast.DeferStmt:
		if c.inLoop {
			c.reject(n, "S13", "defer inside loops is forbidden")
		}
		c.invoke(n.Call, false, false, nil)
	case *ast.SendStmt:
		channel := c.variable(n.Chan)
		c.requireReady(channel, n.Chan)
		if ct, ok := types.Unalias(c.objType(channel)).(*types.Chan); ok {
			if roleOf(c.prog, ct.Elem()) == Private {
				src := c.variable(n.Value)
				c.visited[un(n.Value)] = true
				c.moveToChan(channel, src, n.Value)
				return
			}
			c.exprExpect(n.Value, ct.Elem())
		} else {
			c.expr(n.Value)
		}
		c.touch(channel, ".sync", nil, true)
	case *ast.ReturnStmt:
		if len(n.Results) == 1 && c.currentSig != nil && c.currentSig.Results().Len() > 1 {
			if call, ok := un(n.Results[0]).(*ast.CallExpr); ok && !c.info.Types[call.Fun].IsType() && c.builtin(call) == "" {
				expected := make([]types.Type, c.currentSig.Results().Len())
				for i := range expected {
					expected[i] = c.currentSig.Results().At(i).Type()
				}
				c.invokeWithExpected(call, false, false, nil, expected)
				clear(c.facts)
				clear(c.nonEmpty)
				clear(c.nonNilErrs)
				clear(c.nonZero)
				c.pending = nil
				c.emit(".clear")
				return
			}
		}
		for i, e := range n.Results {
			var expected types.Type
			if c.currentSig != nil && i < c.currentSig.Results().Len() {
				expected = c.currentSig.Results().At(i).Type()
			}
			c.exprExpect(e, expected)
		}
		clear(c.facts)
		clear(c.nonEmpty)
		clear(c.nonNilErrs)
		clear(c.nonZero)
		c.pending = nil
		c.emit(".clear")
	case *ast.IfStmt:
		c.ifStmt(n)
	case *ast.SwitchStmt:
		c.switchStmt(n)
	case *ast.ForStmt:
		c.loop(n)
	case *ast.RangeStmt:
		c.rangeLoop(n)
	case *ast.SelectStmt:
		c.selectStmt(n)
	case *ast.BranchStmt:
		if n.Label != nil || (n.Tok != token.BREAK && n.Tok != token.CONTINUE) {
			c.reject(n, "S16", "only unlabeled break and continue are allowed")
		}
		if !c.inLoop {
			c.reject(n, "S16", "break and continue are only allowed inside loops")
		}
		clear(c.facts)
		clear(c.nonEmpty)
		clear(c.nonNilErrs)
		clear(c.nonZero)
		c.pending = nil
		c.emit(".clear")
	default:
		c.reject(s, "S13", "statement is outside the allowed grammar")
	}
}

func (c *checker) stmtBuiltin(call *ast.CallExpr) bool {
	if call.Ellipsis.IsValid() {
		return false
	}
	switch c.builtin(call) {
	case "delete":
		c.visited[call] = true
		if len(call.Args) != 2 {
			c.reject(call, "S12", "delete requires map and key")
		}
		m := c.variable(call.Args[0])
		c.requireReady(m, call.Args[0])
		mt, ok := types.Unalias(c.objType(m)).(*types.Map)
		if !ok {
			c.reject(call.Args[0], "S12", "delete requires a map")
		}
		c.expr(call.Args[1])
		c.touch(m, "(.lookup "+keyTag(c.prog, mt.Key())+")", nil, true)
		return true
	case "close":
		c.visited[call] = true
		if len(call.Args) != 1 {
			c.reject(call, "S12", "close requires a channel")
		}
		ch := c.variable(call.Args[0])
		c.requireReady(ch, call.Args[0])
		if _, ok := types.Unalias(c.objType(ch)).(*types.Chan); !ok {
			c.reject(call.Args[0], "S12", "close requires a channel")
		}
		c.touch(ch, ".sync", nil, true)
		return true
	case "clear":
		c.visited[call] = true
		if len(call.Args) != 1 {
			c.reject(call, "S12", "clear requires a slice or map")
		}
		src := c.variable(call.Args[0])
		c.requireReady(src, call.Args[0])
		switch types.Unalias(c.objType(src)).(type) {
		case *types.Slice, *types.Map:
			c.borrow(src)
		default:
			c.reject(call.Args[0], "S12", "clear requires a slice or map")
		}
		return true
	case "copy":
		c.visited[call] = true
		if len(call.Args) != 2 {
			c.reject(call, "S12", "copy requires destination and source")
		}
		dstSlice := c.variable(call.Args[0])
		c.requireReady(dstSlice, call.Args[0])
		if _, ok := types.Unalias(c.objType(dstSlice)).(*types.Slice); !ok {
			c.reject(call.Args[0], "S12", "copy destination must be a slice")
		}
		c.emitArgBorrow(call.Args[1])
		c.borrow(dstSlice)
		return true
	}
	return false
}

func (c *checker) multiAssign(n *ast.AssignStmt) {
	if len(n.Rhs) != 1 {
		c.reject(n, "S13", "multi-value assignment requires a single call, map lookup, or channel receive")
	}
	dsts := make([]types.Object, len(n.Lhs))
	for i, lhs := range n.Lhs {
		id, ok := un(lhs).(*ast.Ident)
		if !ok {
			c.reject(lhs, "S13", "multi-value assignment targets must be variables or _")
		}
		if id.Name == "_" {
			dsts[i] = nil
			continue
		}
		if n.Tok == token.DEFINE {
			if c.info.Defs[id] != nil {
				c.name(id)
			}
		}
		obj := c.variable(id)
		objT := c.objType(obj)
		if !c.isVerifiedType(objT) {
			c.reject(id, "S05", "variable type is outside the verified grammar")
		}
		if ot, key, ok := c.prog.MatchOpaqueType(objT); ok {
			c.validateOpaqueTypeArgs(id, objT)
			c.usedOpaques[key] = ot
		}
		dsts[i] = obj
	}

	rhs := un(n.Rhs[0])
	c.visited[rhs] = true
	switch r := rhs.(type) {
	case *ast.IndexExpr:
		if len(dsts) != 2 {
			c.reject(n, "S13", "comma-ok map lookup expects two targets")
		}
		m := c.variable(r.X)
		c.requireReady(m, r.X)
		mt, ok := types.Unalias(c.objType(m)).(*types.Map)
		if !ok {
			c.reject(r.X, "S10", "comma-ok index requires a map")
		}
		c.expr(r.Index)
		c.touch(m, "(.lookup "+keyTag(c.prog, mt.Key())+")", nil, false)
		for i, dst := range dsts {
			if dst != nil {
				if c.handle(c.objType(dst)) {
					c.reject(n.Lhs[i], "S13", "map lookup returns data values only")
				}
				c.fresh(dst)
				c.killObj(dst, n.Lhs[i])
			}
		}
	case *ast.UnaryExpr:
		if r.Op != token.ARROW || len(dsts) != 2 {
			c.reject(n, "S13", "comma-ok receive expects <-ch with two targets")
		}
		ch := c.variable(r.X)
		c.requireReady(ch, r.X)
		ct, ok := types.Unalias(c.objType(ch)).(*types.Chan)
		if !ok {
			c.reject(r.X, "S13", "receive requires a channel")
		}
		if roleOf(c.prog, ct.Elem()) == Private {
			if dsts[0] != nil {
				if !c.isPrivateRef(dsts[0]) {
					c.reject(n.Lhs[0], "S13", "channel move receive target must be a private handle")
				}
				c.recvMove(ch, dsts[0])
				c.killObj(dsts[0], n.Lhs[0])
			} else {
				c.touch(ch, ".sync", nil, false)
			}
			if dsts[1] != nil {
				if c.handle(c.objType(dsts[1])) {
					c.reject(n.Lhs[1], "S13", "comma-ok flag must be pure data")
				}
				c.fresh(dsts[1])
				c.killObj(dsts[1], n.Lhs[1])
			}
			return
		}
		c.touch(ch, ".sync", nil, false)
		for i, dst := range dsts {
			if dst != nil {
				if c.handle(c.objType(dst)) {
					c.reject(n.Lhs[i], "S13", "channel receive returns data values only")
				}
				c.fresh(dst)
				c.killObj(dst, n.Lhs[i])
			}
		}
	case *ast.CallExpr:
		contract, isExt, aliased := c.invoke(r, false, true, dsts)
		hIdx, eIdx, hasFallible := -1, -1, false
		if isExt {
			hIdx, eIdx, hasFallible = contract.FalliblePair()
		}
		for i, dst := range dsts {
			if dst == nil {
				continue
			}
			if hasFallible && i == hIdx {
				continue
			}
			c.fresh(dst)
			if !isExt && aliased && c.isPrivateRef(dst) {
				c.markNonUnique(dst)
			}
		}
		for i, dst := range dsts {
			if dst != nil {
				c.killObj(dst, n.Lhs[i])
			}
		}
		if hasFallible && hIdx < len(dsts) && eIdx < len(dsts) && dsts[hIdx] != nil && dsts[eIdx] != nil {
			c.pending = append([]pendingEntry{{err: dsts[eIdx], handle: dsts[hIdx]}}, c.pending...)
		}
	default:
		c.reject(n.Rhs[0], "S13", "multi-value assignment requires a call, map lookup, or channel receive")
	}
}

func (c *checker) ifStmt(n *ast.IfStmt) {
	if n.Init != nil {
		c.statement(n.Init)
	}
	c.expr(n.Cond)
	savedFacts := maps.Clone(c.facts)
	savedNonEmpty := maps.Clone(c.nonEmpty)
	savedNonNil := maps.Clone(c.nonNilErrs)
	savedNonZero := maps.Clone(c.nonZero)
	savedUnique := maps.Clone(c.unique)
	savedMoved := maps.Clone(c.moved)
	savedPending := clonePending(c.pending)

	errNonNil, isNonNil := c.recognizeErrCmp(n.Cond, token.NEQ)
	errIsNil, isNil := c.recognizeErrCmp(n.Cond, token.EQL)
	neVar, hasNonEmpty := c.recognizeNonEmpty(n.Cond)
	ieVar, hasIsEmpty := c.recognizeIsEmpty(n.Cond)
	nzVar, hasNonZero := c.recognizeNonZero(n.Cond)
	izVar, hasIsZero := c.recognizeIsZero(n.Cond)

	yes := c.branch(func() {
		c.guard(n.Cond)
		if hasNonEmpty {
			c.nonEmpty[neVar] = true
			c.guardZero(neVar)
		}
		if isNil {
			c.activateFor(errIsNil)
		}
		if isNonNil {
			c.nonNilErrs[errNonNil] = true
		}
		if hasNonZero {
			c.nonZero[nzVar] = true
		}
		c.stmts(n.Body)
	})
	thenUnique := c.unique
	thenMoved := c.moved

	c.facts = maps.Clone(savedFacts)
	c.nonEmpty = maps.Clone(savedNonEmpty)
	c.nonNilErrs = maps.Clone(savedNonNil)
	c.nonZero = maps.Clone(savedNonZero)
	c.unique = maps.Clone(savedUnique)
	c.moved = maps.Clone(savedMoved)
	c.pending = clonePending(savedPending)
	no := ".done"
	if n.Else != nil {
		no = c.branch(func() {
			if hasIsEmpty {
				c.nonEmpty[ieVar] = true
				c.guardZero(ieVar)
			}
			if isNonNil {
				c.activateFor(errNonNil)
			}
			if isNil {
				c.nonNilErrs[errIsNil] = true
			}
			if hasIsZero {
				c.nonZero[izVar] = true
			}
			switch el := n.Else.(type) {
			case *ast.BlockStmt:
				c.stmts(el)
			case *ast.IfStmt:
				c.statement(el)
			default:
				c.reject(n.Else, "S16", "else requires a block or else-if")
			}
		})
	}
	elseUnique := c.unique
	elseMoved := c.moved

	clear(c.facts)
	clear(c.nonEmpty)
	c.unique = make(map[types.Object]bool)
	for obj := range savedUnique {
		if thenUnique[obj] && elseUnique[obj] {
			c.unique[obj] = true
		}
	}
	c.moved = make(map[types.Object]bool)
	for obj := range savedMoved {
		c.moved[obj] = true
	}
	for obj := range thenMoved {
		c.moved[obj] = true
	}
	for obj := range elseMoved {
		c.moved[obj] = true
	}
	c.emit(".choice " + yes + " " + no)

	basePending := c.keepUnmodified(savedPending, n.Body, n.Else)
	c.nonNilErrs = make(map[types.Object]bool)
	for obj := range savedNonNil {
		if c.noWriteTo(obj, n.Body) && c.noWriteTo(obj, n.Else) {
			c.nonNilErrs[obj] = true
		}
	}
	c.nonZero = make(map[types.Object]bool)
	for obj := range savedNonZero {
		if c.noWriteTo(obj, n.Body) && c.noWriteTo(obj, n.Else) {
			c.nonZero[obj] = true
		}
	}
	c.pending = basePending
	if n.Else == nil && alwaysReturns(n.Body) {
		if hasIsEmpty {
			c.nonEmpty[ieVar] = true
			c.guardZero(ieVar)
		}
		if hasIsZero {
			c.nonZero[izVar] = true
		}
		if isNonNil {
			c.activateFor(errNonNil)
		} else if isNil {
			c.nonNilErrs[errIsNil] = true
		}
	}
}

func (c *checker) switchStmt(n *ast.SwitchStmt) {
	if n.Init != nil {
		c.statement(n.Init)
	}
	if n.Tag != nil {
		c.expr(n.Tag)
	}
	savedFacts := maps.Clone(c.facts)
	savedNonEmpty := maps.Clone(c.nonEmpty)
	savedNonNil := maps.Clone(c.nonNilErrs)
	savedNonZero := maps.Clone(c.nonZero)
	savedUnique := maps.Clone(c.unique)
	savedMoved := maps.Clone(c.moved)
	savedPending := clonePending(c.pending)

	c.visited[n.Body] = true
	clauses := make([]*ast.CaseClause, len(n.Body.List))
	for i, s := range n.Body.List {
		cc, ok := s.(*ast.CaseClause)
		if !ok {
			c.reject(s, "S16", "expected case clause in switch")
		}
		c.visited[cc] = true
		for _, bodyStmt := range cc.Body {
			if br, ok := bodyStmt.(*ast.BranchStmt); ok && br.Tok == token.FALLTHROUGH {
				c.reject(br, "S16", "fallthrough is outside the subset")
			}
		}
		clauses[i] = cc
	}
	branches := make([]string, len(clauses))
	mergedUnique := maps.Clone(savedUnique)
	mergedMoved := maps.Clone(savedMoved)
	for i, cc := range clauses {
		c.facts = maps.Clone(savedFacts)
		c.nonEmpty = maps.Clone(savedNonEmpty)
		c.nonNilErrs = maps.Clone(savedNonNil)
		c.nonZero = maps.Clone(savedNonZero)
		c.unique = maps.Clone(savedUnique)
		c.moved = maps.Clone(savedMoved)
		c.pending = clonePending(savedPending)
		branches[i] = c.branch(func() {
			for _, expr := range cc.List {
				c.expr(expr)
			}
			for _, st := range cc.Body {
				c.statement(st)
			}
		})
		for obj := range mergedUnique {
			if !c.unique[obj] {
				delete(mergedUnique, obj)
			}
		}
		for obj := range c.moved {
			mergedMoved[obj] = true
		}
	}
	plan := ".done"
	for i := len(branches) - 1; i >= 0; i-- {
		plan = "(.choice " + branches[i] + " " + plan + ")"
	}
	*c.block = append(*c.block, plan)
	clear(c.facts)
	clear(c.nonEmpty)
	c.nonNilErrs = make(map[types.Object]bool)
	c.nonZero = make(map[types.Object]bool)
	c.unique = mergedUnique
	c.moved = mergedMoved
	c.pending = c.keepUnmodified(savedPending, n.Body, nil)
}

func zero(e ast.Expr) bool {
	l, ok := un(e).(*ast.BasicLit)
	return ok && l.Kind == token.INT && l.Value == "0"
}

func one(e ast.Expr) bool {
	l, ok := un(e).(*ast.BasicLit)
	return ok && l.Kind == token.INT && l.Value == "1"
}

func (c *checker) lenVar(e ast.Expr) (types.Object, bool) {
	length, ok := un(e).(*ast.CallExpr)
	if !ok || c.builtin(length) != "len" || len(length.Args) != 1 {
		return nil, false
	}
	id, ok := un(length.Args[0]).(*ast.Ident)
	if !ok {
		return nil, false
	}
	a, ok := c.info.ObjectOf(id).(*types.Var)
	if !ok || a.IsField() || !isSequence(c.objType(a)) {
		return nil, false
	}
	return a, true
}

func (c *checker) lowerZero(e ast.Expr) (types.Object, bool) {
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	var idExpr ast.Expr
	switch {
	case cmp.Op == token.LEQ && zero(cmp.X):
		idExpr = cmp.Y
	case cmp.Op == token.GEQ && zero(cmp.Y):
		idExpr = cmp.X
	default:
		return nil, false
	}
	id, ok := un(idExpr).(*ast.Ident)
	if !ok {
		return nil, false
	}
	v, ok := c.info.Uses[id].(*types.Var)
	if !ok || v.IsField() {
		return nil, false
	}
	return v, true
}

func (c *checker) upper(e ast.Expr) (pair, bool) {
	if e == nil {
		return pair{}, false
	}
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok {
		return pair{}, false
	}
	var idExpr, lenExpr ast.Expr
	switch cmp.Op {
	case token.LSS:
		idExpr, lenExpr = cmp.X, cmp.Y
	case token.GTR:
		lenExpr, idExpr = cmp.X, cmp.Y
	default:
		return pair{}, false
	}
	id, ok := un(idExpr).(*ast.Ident)
	if !ok {
		return pair{}, false
	}
	i, ok := c.info.Uses[id].(*types.Var)
	if !ok || c.objType(i) != types.Typ[types.Int] {
		return pair{}, false
	}
	a, ok := c.lenVar(lenExpr)
	if !ok {
		return pair{}, false
	}
	return pair{i, a}, true
}

func (c *checker) guard(e ast.Expr) {
	both, ok := un(e).(*ast.BinaryExpr)
	if !ok || both.Op != token.LAND {
		return
	}
	if lowV, ok1 := c.lowerZero(both.X); ok1 {
		if p, ok2 := c.upper(both.Y); ok2 && lowV == p.index {
			c.facts[p] = true
			c.emit(".atom (.guard " + c.reg(p.index) + " " + c.reg(p.base) + ")")
			return
		}
	}
	if p, ok1 := c.upper(both.X); ok1 {
		if lowV, ok2 := c.lowerZero(both.Y); ok2 && lowV == p.index {
			c.facts[p] = true
			c.emit(".atom (.guard " + c.reg(p.index) + " " + c.reg(p.base) + ")")
		}
	}
}

func (c *checker) recognizeNonEmpty(e ast.Expr) (types.Object, bool) {
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch cmp.Op {
	case token.GTR:
		if zero(cmp.Y) {
			return c.lenVar(cmp.X)
		}
	case token.LSS:
		if zero(cmp.X) {
			return c.lenVar(cmp.Y)
		}
	case token.GEQ:
		if one(cmp.Y) {
			return c.lenVar(cmp.X)
		}
	case token.LEQ:
		if one(cmp.X) {
			return c.lenVar(cmp.Y)
		}
	case token.NEQ:
		if zero(cmp.Y) {
			return c.lenVar(cmp.X)
		}
		if zero(cmp.X) {
			return c.lenVar(cmp.Y)
		}
	}
	return nil, false
}

func (c *checker) recognizeIsEmpty(e ast.Expr) (types.Object, bool) {
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch cmp.Op {
	case token.EQL:
		if zero(cmp.Y) {
			return c.lenVar(cmp.X)
		}
		if zero(cmp.X) {
			return c.lenVar(cmp.Y)
		}
	case token.LEQ:
		if zero(cmp.Y) {
			return c.lenVar(cmp.X)
		}
	case token.LSS:
		if one(cmp.Y) {
			return c.lenVar(cmp.X)
		}
	}
	return nil, false
}

func (c *checker) nonRefVar(e ast.Expr) (types.Object, bool) {
	id, ok := un(e).(*ast.Ident)
	if !ok {
		return nil, false
	}
	v, ok := c.info.Uses[id].(*types.Var)
	if !ok || v.IsField() || c.handle(c.objType(v)) {
		return nil, false
	}
	return v, true
}

func (c *checker) recognizeNonZero(e ast.Expr) (types.Object, bool) {
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch cmp.Op {
	case token.NEQ:
		if zero(cmp.Y) {
			return c.nonRefVar(cmp.X)
		}
		if zero(cmp.X) {
			return c.nonRefVar(cmp.Y)
		}
	case token.GTR:
		if zero(cmp.Y) {
			return c.nonRefVar(cmp.X)
		}
		if zero(cmp.X) {
			return c.nonRefVar(cmp.Y)
		}
	case token.LSS:
		if zero(cmp.X) {
			return c.nonRefVar(cmp.Y)
		}
		if zero(cmp.Y) {
			return c.nonRefVar(cmp.X)
		}
	case token.GEQ:
		if one(cmp.Y) {
			return c.nonRefVar(cmp.X)
		}
	case token.LEQ:
		if one(cmp.X) {
			return c.nonRefVar(cmp.Y)
		}
	}
	return nil, false
}

func (c *checker) recognizeIsZero(e ast.Expr) (types.Object, bool) {
	cmp, ok := un(e).(*ast.BinaryExpr)
	if !ok || cmp.Op != token.EQL {
		return nil, false
	}
	if zero(cmp.Y) {
		return c.nonRefVar(cmp.X)
	}
	if zero(cmp.X) {
		return c.nonRefVar(cmp.Y)
	}
	return nil, false
}

func (c *checker) isCountedLoop(n *ast.ForStmt) bool {
	init, ok := n.Init.(*ast.AssignStmt)
	post, inc := n.Post.(*ast.IncDecStmt)
	if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 || !zero(init.Rhs[0]) || !inc || post.Tok != token.INC {
		return false
	}
	p, ok := c.upper(n.Cond)
	if !ok {
		return false
	}
	initID, ok1 := un(init.Lhs[0]).(*ast.Ident)
	postID, ok2 := un(post.X).(*ast.Ident)
	if !ok1 || !ok2 {
		return false
	}
	return p.index == c.info.ObjectOf(initID) && p.index == c.info.ObjectOf(postID)
}

func (c *checker) loop(n *ast.ForStmt) {
	prevLoop := c.inLoop
	if n.Init == nil && n.Post == nil {
		clear(c.facts)
		clear(c.nonEmpty)
		clear(c.nonNilErrs)
		clear(c.nonZero)
		clear(c.unique)
		savedMoved := maps.Clone(c.moved)
		c.pending = nil
		c.emit(".clear")
		c.inLoop = true
		body := c.branch(func() {
			if n.Cond != nil {
				c.expr(n.Cond)
				c.guard(n.Cond)
				if ne, ok := c.recognizeNonEmpty(n.Cond); ok {
					c.nonEmpty[ne] = true
					c.guardZero(ne)
				}
				if nz, ok := c.recognizeNonZero(n.Cond); ok {
					c.nonZero[nz] = true
				}
			}
			c.stmts(n.Body)
		})
		c.inLoop = prevLoop
		clear(c.facts)
		clear(c.nonEmpty)
		clear(c.nonNilErrs)
		clear(c.nonZero)
		clear(c.unique)
		c.moved = savedMoved
		c.pending = nil
		c.emit(".loop " + body)
		return
	}
	if c.isCountedLoop(n) {
		clear(c.facts)
		clear(c.nonEmpty)
		clear(c.nonNilErrs)
		clear(c.nonZero)
		clear(c.unique)
		savedMoved := maps.Clone(c.moved)
		c.pending = nil
		c.emit(".clear")
		init := n.Init.(*ast.AssignStmt)
		post := n.Post.(*ast.IncDecStmt)
		c.visited[post] = true
		c.statement(init)
		p, _ := c.upper(n.Cond)
		c.locked[p.index] = true
		counter := c.reg(p.index)
		c.emit(".atom (.zero " + counter + ")")
		c.inLoop = true
		body := c.branch(func() {
			c.expr(n.Cond)
			c.emit(".atom (.test " + counter + " " + c.reg(p.base) + ")")
			c.facts[p] = true
			c.stmts(n.Body)
			c.emit(".atom (.inc " + counter + ")")
		})
		c.inLoop = prevLoop
		delete(c.locked, p.index)
		clear(c.facts)
		clear(c.nonEmpty)
		clear(c.nonNilErrs)
		clear(c.nonZero)
		clear(c.unique)
		c.moved = savedMoved
		c.pending = nil
		c.emit(".loop " + body)
		return
	}
	if n.Init != nil {
		c.statement(n.Init)
	}
	clear(c.facts)
	clear(c.nonEmpty)
	clear(c.nonNilErrs)
	clear(c.nonZero)
	clear(c.unique)
	savedMoved := maps.Clone(c.moved)
	c.pending = nil
	c.emit(".clear")
	body := c.branch(func() {
		if n.Cond != nil {
			c.expr(n.Cond)
			c.guard(n.Cond)
			if ne, ok := c.recognizeNonEmpty(n.Cond); ok {
				c.nonEmpty[ne] = true
				c.guardZero(ne)
			}
			if nz, ok := c.recognizeNonZero(n.Cond); ok {
				c.nonZero[nz] = true
			}
		}
		c.inLoop = true
		c.stmts(n.Body)
		c.inLoop = false
		if n.Post != nil {
			c.statement(n.Post)
		}
	})
	c.inLoop = prevLoop
	clear(c.facts)
	clear(c.nonEmpty)
	clear(c.nonNilErrs)
	clear(c.nonZero)
	clear(c.unique)
	c.moved = savedMoved
	c.pending = nil
	c.emit(".loop " + body)
}

func (c *checker) rangeLoop(n *ast.RangeStmt) {
	srcType := c.typeOf(n.X)
	isIntRange := isIntegerType(srcType)
	var src types.Object
	isChanRange := false
	isChanMove := false
	if isIntRange {
		c.expr(n.X)
		if n.Value != nil {
			c.reject(n.Value, "S17", "integer range produces at most one loop variable")
		}
	} else {
		src = c.variable(n.X)
		c.requireReady(src, n.X)
		st := c.objType(src)
		switch u := types.Unalias(st).(type) {
		case *types.Chan:
			isChanRange = true
			isChanMove = roleOf(c.prog, u.Elem()) == Private
			if n.Value != nil {
				c.reject(n.Value, "S17", "channel range produces at most one loop variable")
			}
		case *types.Slice, *types.Map:
			c.borrow(src)
		default:
			if !isSequence(st) {
				c.reject(n.X, "S17", "range requires a slice, array, string, map, channel, or integer")
			}
		}
	}

	var kObj, vObj types.Object
	if n.Key != nil {
		id, ok := un(n.Key).(*ast.Ident)
		if !ok {
			c.reject(n.Key, "S17", "range key must be a variable or _")
		}
		if id.Name != "_" {
			if n.Tok == token.DEFINE && c.info.Defs[id] != nil {
				c.name(id)
			}
			kObj = c.variable(id)
			if isChanMove {
				if !c.isPrivateRef(kObj) {
					c.reject(id, "S17", "range over handle channel produces a private handle")
				}
			} else if c.handle(c.objType(kObj)) {
				c.reject(id, "S17", "range key must be pure data")
			}
		}
	}
	if n.Value != nil {
		id, ok := un(n.Value).(*ast.Ident)
		if !ok {
			c.reject(n.Value, "S17", "range value must be a variable or _")
		}
		if id.Name != "_" {
			if n.Tok == token.DEFINE && c.info.Defs[id] != nil {
				c.name(id)
			}
			vObj = c.variable(id)
			if c.handle(c.objType(vObj)) {
				c.reject(id, "S17", "range value must be pure data")
			}
		}
	}
	clear(c.facts)
	clear(c.nonEmpty)
	clear(c.nonNilErrs)
	clear(c.nonZero)
	clear(c.unique)
	savedMoved := maps.Clone(c.moved)
	c.pending = nil
	c.emit(".clear")
	prevLoop := c.inLoop
	c.inLoop = true
	body := c.branch(func() {
		if isChanRange {
			if isChanMove && kObj != nil {
				c.recvMove(src, kObj)
			} else {
				c.touch(src, ".sync", nil, false)
				if kObj != nil {
					c.fresh(kObj)
				}
			}
		} else {
			if kObj != nil {
				c.fresh(kObj)
			}
			if vObj != nil {
				c.fresh(vObj)
			}
		}
		c.stmts(n.Body)
	})
	c.inLoop = prevLoop
	clear(c.facts)
	clear(c.nonEmpty)
	clear(c.nonNilErrs)
	clear(c.nonZero)
	clear(c.unique)
	c.moved = savedMoved
	c.pending = nil
	c.emit(".loop " + body)
}

func (c *checker) selectStmt(n *ast.SelectStmt) {
	c.visited[n.Body] = true
	if len(n.Body.List) == 0 {
		c.reject(n, "S16", "empty select blocks forever and is outside the subset")
	}
	savedFacts := maps.Clone(c.facts)
	savedNonEmpty := maps.Clone(c.nonEmpty)
	savedNonNil := maps.Clone(c.nonNilErrs)
	savedNonZero := maps.Clone(c.nonZero)
	savedUnique := maps.Clone(c.unique)
	savedMoved := maps.Clone(c.moved)
	savedPending := clonePending(c.pending)

	clauses := make([]*ast.CommClause, len(n.Body.List))
	for i, s := range n.Body.List {
		cc, ok := s.(*ast.CommClause)
		if !ok {
			c.reject(s, "S16", "expected comm clause in select")
		}
		c.visited[cc] = true
		clauses[i] = cc
	}
	branches := make([]string, len(clauses))
	mergedUnique := maps.Clone(savedUnique)
	mergedMoved := maps.Clone(savedMoved)
	for i, cc := range clauses {
		c.facts = maps.Clone(savedFacts)
		c.nonEmpty = maps.Clone(savedNonEmpty)
		c.nonNilErrs = maps.Clone(savedNonNil)
		c.nonZero = maps.Clone(savedNonZero)
		c.unique = maps.Clone(savedUnique)
		c.moved = maps.Clone(savedMoved)
		c.pending = clonePending(savedPending)
		branches[i] = c.branch(func() {
			if cc.Comm != nil {
				c.visited[cc.Comm] = true
				switch comm := cc.Comm.(type) {
				case *ast.SendStmt:
					ch := c.variable(comm.Chan)
					c.requireReady(ch, comm.Chan)
					if ct, ok := types.Unalias(c.objType(ch)).(*types.Chan); ok && roleOf(c.prog, ct.Elem()) == Private {
						src := c.variable(comm.Value)
						c.visited[un(comm.Value)] = true
						c.moveToChan(ch, src, comm.Value)
					} else {
						if ct, ok := types.Unalias(c.objType(ch)).(*types.Chan); ok {
							c.exprExpect(comm.Value, ct.Elem())
						} else {
							c.expr(comm.Value)
						}
						c.touch(ch, ".sync", nil, true)
					}
				case *ast.ExprStmt:
					u, ok := un(comm.X).(*ast.UnaryExpr)
					if !ok || u.Op != token.ARROW {
						c.reject(comm, "S16", "select case must be a channel send or receive")
					}
					c.visited[u] = true
					ch := c.variable(u.X)
					c.requireReady(ch, u.X)
					c.touch(ch, ".sync", nil, false)
				case *ast.AssignStmt:
					if len(comm.Lhs) != 1 || len(comm.Rhs) != 1 {
						c.reject(comm, "S16", "select receive supports a single destination variable")
					}
					u, ok := un(comm.Rhs[0]).(*ast.UnaryExpr)
					if !ok || u.Op != token.ARROW {
						c.reject(comm.Rhs[0], "S16", "select receive requires <-ch")
					}
					c.visited[u] = true
					ch := c.variable(u.X)
					c.requireReady(ch, u.X)
					ct, _ := types.Unalias(c.objType(ch)).(*types.Chan)
					isMove := ct != nil && roleOf(c.prog, ct.Elem()) == Private
					id, ok := un(comm.Lhs[0]).(*ast.Ident)
					if !ok {
						c.reject(comm.Lhs[0], "S16", "select receive target must be a variable or _")
					}
					if id.Name != "_" {
						if comm.Tok == token.DEFINE {
							c.name(id)
						}
						dst := c.variable(id)
						if isMove {
							if !c.isPrivateRef(dst) {
								c.reject(id, "S16", "select receive from handle channel requires a private handle destination")
							}
							c.recvMove(ch, dst)
						} else {
							if c.handle(c.objType(dst)) {
								c.reject(id, "S16", "select receive destination must be pure data")
							}
							c.touch(ch, ".sync", nil, false)
							c.fresh(dst)
						}
						c.kill(id)
					} else {
						c.touch(ch, ".sync", nil, false)
					}
				default:
					c.reject(comm, "S16", "unsupported select comm clause")
				}
			}
			for _, st := range cc.Body {
				c.statement(st)
			}
		})
		for obj := range mergedUnique {
			if !c.unique[obj] {
				delete(mergedUnique, obj)
			}
		}
		for obj := range c.moved {
			mergedMoved[obj] = true
		}
	}
	plan := branches[len(branches)-1]
	for i := len(branches) - 2; i >= 0; i-- {
		plan = "(.choice " + branches[i] + " " + plan + ")"
	}
	*c.block = append(*c.block, plan)
	clear(c.facts)
	clear(c.nonEmpty)
	c.nonNilErrs = make(map[types.Object]bool)
	c.nonZero = make(map[types.Object]bool)
	c.unique = mergedUnique
	c.moved = mergedMoved
	c.pending = c.keepUnmodified(savedPending, n.Body, nil)
}
