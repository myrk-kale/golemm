package lean

import (
	"context"
	"testing"
	"time"

	"github.com/myrk-kale/golemm/internal/check"
	"github.com/myrk-kale/golemm/internal/frontend"
)

func TestAudit(t *testing.T) {
	const ok = "'Golemm.Frontend.verified0' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
	if err := audit(ok, 1); err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{"", ok + ok, ok + "warning", "'Golemm.Frontend.verified0' depends on axioms: [sorryAx]", "'Golemm.Frontend.verified1' does not depend on any axioms"} {
		if audit(s, 1) == nil {
			t.Fatalf("trusted %q", s)
		}
	}
}

func TestKernelRejectsBadPlansAndFrontendMismatches(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()

	// Valid baseline: func f(p *int) {} with matching frontend AST.
	sig := check.Signature{ID: 1, Parameters: []check.Role{check.Private}}
	regP := "⟨0,2,⟨.cell,(.atom 2)⟩⟩"
	regF := "⟨1,2,⟨.cell,(.atom 1000001)⟩⟩"
	regErr := "⟨2,2,⟨.integer,(.atom 99)⟩⟩"
	regA := "⟨3,2,⟨.integer,(.atom 2)⟩⟩"
	regD := "⟨4,2,⟨.integer,(.atom 2)⟩⟩"
	validPlan := "(.seq (.atom (.fresh " + regP + ")) (.atom (.alias " + regP + " " + regP + ")))"
	validFuncAST := "⟨⟨1,[1],false⟩,[" + regP + "],.nil⟩"
	validAST := "⟨[" + validFuncAST + "],[]⟩"

	e := check.Evidence{Functions: []check.Function{{Name: "f", Signature: sig, Plan: validPlan}}}
	fe := frontend.Artifact{LeanSProg: validAST}
	if err := Replay(ctx, e, fe); err != nil {
		t.Fatalf("valid baseline rejected: %v", err)
	}

	// Sharded positive replay: cached run + cache hit + uncached verify mode.
	cacheDir := t.TempDir()
	shardedFE := frontend.Artifact{
		LeanSProg:      validAST,
		FuncASTs:       []string{validFuncAST},
		BoundariesLean: "[]",
	}
	if err := ReplayWithOptions(ctx, e, shardedFE, ReplayOptions{UseCache: true, Workers: 2, CacheDir: cacheDir}); err != nil {
		t.Fatalf("sharded replay rejected valid function: %v", err)
	}
	if err := ReplayWithOptions(ctx, e, shardedFE, ReplayOptions{UseCache: true, Workers: 2, CacheDir: cacheDir}); err != nil {
		t.Fatalf("cached sharded replay failed: %v", err)
	}
	if err := ReplayWithOptions(ctx, e, shardedFE, ReplayOptions{UseCache: false, Workers: 1}); err != nil {
		t.Fatalf("uncached sharded replay failed: %v", err)
	}

	// Adversarial mutation 1: analyzer falsely drops Spawn=true on a go f(p) statement.
	goAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.goCall ⟨1,[1],false⟩ (.cons (.varRead " + regP + ") 10 .nil)) .nil)⟩],[]⟩"
	eSpoofedSync := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: sig, Plan: validPlan}},
		Calls:     []check.Call{{Callee: sig, Arguments: sig.Parameters, Spawn: false}},
	}
	if Replay(ctx, eSpoofedSync, frontend.Artifact{LeanSProg: goAST}) == nil {
		t.Fatal("kernel accepted spoofed synchronous call for a go statement in AST")
	}

	// Adversarial mutation 2: analyzer omits an uninitialized dereference from its Plan.
	derefAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.assignLVal (.deref " + regP + " []) .zeroLit) .nil)⟩],[]⟩"
	eOmittedDeref := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: ".done"}},
	}
	if Replay(ctx, eOmittedDeref, frontend.Artifact{LeanSProg: derefAST}) == nil {
		t.Fatal("kernel accepted plan that omitted dereference present in frontend AST")
	}

	// Adversarial mutation 3: external call in AST tries to pass a private handle across `go`
	// even if a corrupted boundary declares allowSpawn = true.
	goExtAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.goExtCall 77 (.cons (.varRead " + regP + ") 20 .nil)) .nil)⟩],[⟨77,[.borrow],false,[],true⟩]⟩"
	eGoExt := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: sig, Plan: "(.seq (.atom (.fresh " + regP + ")) (.seq (.atom (.alias " + regP + " " + regP + ")) (.atom (.borrow " + regP + "))))"}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID: 77,
			Arguments:  []check.Role{check.Private},
			Spawn:      true,
		}},
	}
	if Replay(ctx, eGoExt, frontend.Artifact{LeanSProg: goExtAST}) == nil {
		t.Fatal("kernel accepted private handle crossing go boundary to external package")
	}

	// Adversarial mutation 4: analyzer silently drops an external call from ExternalCalls.
	extAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.extCallStmt 55 (.cons .zeroLit 30 .nil)) .nil)⟩],[⟨55,[.data],false,[],false⟩]⟩"
	eOmittedExt := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: ".done"}},
	}
	if Replay(ctx, eOmittedExt, frontend.Artifact{LeanSProg: extAST}) == nil {
		t.Fatal("kernel accepted evidence that omitted an external call present in AST")
	}

	// Adversarial mutation 5: fallible handle used before err == nil check.
	fallibleAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.multiAssign [some " + regF + ",some " + regErr + "] (.extCall 88 (.cons .zeroLit 10 .nil))) (.cons (.deferExtCall 89 (.cons (.varRead " + regF + ") 20 .nil)) .nil))⟩],[⟨88,[.data],false,[.fallibleHandle,.errVal],false⟩,⟨89,[.borrow],false,[.errVal],false⟩]⟩"
	eForgedFallible := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: check.Signature{ID: 1},
			Plan:      "(.seq (.atom (.fresh " + regF + ")) (.seq (.atom (.fresh " + regErr + ")) (.atom (.alias " + regF + " ⟨9223372036854775828,2,⟨.cell,(.atom 1000001)⟩⟩))))",
		}},
		ExternalCalls: []check.ExternalCall{
			{BoundaryID: 88, Arguments: []check.Role{check.Value}, ReturnRoles: []check.Role{check.Private, check.Value}},
			{BoundaryID: 89, Arguments: []check.Role{check.Private}},
		},
	}
	if Replay(ctx, eForgedFallible, frontend.Artifact{LeanSProg: fallibleAST}) == nil {
		t.Fatal("kernel accepted fallible handle used before err == nil guard")
	}

	// Adversarial mutation 6: callback passed to external boundary is not a verified internal function.
	cbAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.extCallStmt 90 (.cons (.funcRef ⟨99,[],false⟩) 10 .nil)) .nil)⟩],[⟨90,[.callback],false,[],false⟩]⟩"
	eBadCB := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: ".done"}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID: 90,
			Arguments:  []check.Role{check.Callback},
			Callbacks:  []check.Signature{{ID: 99}},
		}},
	}
	if Replay(ctx, eBadCB, frontend.Artifact{LeanSProg: cbAST}) == nil {
		t.Fatal("kernel accepted unverified callback signature at external boundary")
	}

	// Adversarial mutation 7: analyzer silently drops a deferExtCall from ExternalCalls.
	deferExtAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.deferExtCall 55 (.cons .zeroLit 30 .nil)) .nil)⟩],[⟨55,[.data],false,[],false⟩]⟩"
	eOmittedDeferExt := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: ".done"}},
	}
	if Replay(ctx, eOmittedDeferExt, frontend.Artifact{LeanSProg: deferExtAST}) == nil {
		t.Fatal("kernel accepted evidence that omitted a deferred external call")
	}

	// Adversarial mutation 8: err.Error() called on an uninitialized/unproven error variable.
	errMsgAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.varInit " + regErr + " (.pure (.errMsg " + regErr + "))) .nil)⟩],[]⟩"
	eBadErrMsg := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: "(.atom (.fresh " + regErr + "))"}},
	}
	if Replay(ctx, eBadErrMsg, frontend.Artifact{LeanSProg: errMsgAST}) == nil {
		t.Fatal("kernel accepted unguarded err.Error() access")
	}

	// Adversarial mutation 9: ArgMode.read private handle crossing `go` boundary.
	goReadAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.goExtCall 78 (.cons (.varRead " + regP + ") 20 .nil)) .nil)⟩],[⟨78,[.read],false,[],true⟩]⟩"
	eGoRead := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: sig, Plan: "(.seq (.atom (.fresh " + regP + ")) (.seq (.atom (.alias " + regP + " " + regP + ")) (.atom (.borrow " + regP + "))))"}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID: 78,
			Arguments:  []check.Role{check.Private},
			Spawn:      true,
		}},
	}
	if Replay(ctx, eGoRead, frontend.Artifact{LeanSProg: goReadAST}) == nil {
		t.Fatal("kernel accepted read-mode private handle crossing go boundary")
	}

	// Adversarial mutation 10: unguarded variable division (.divVar) without d != 0 guard.
	divAST := "⟨[⟨⟨1,[0,0],false⟩,[" + regA + "," + regD + "],(.cons (.varInit " + regA + " (.pure (.binary .divVar (.varRead " + regA + ") (.varRead " + regD + ")))) .nil)⟩],[]⟩"
	eBadDiv := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: check.Signature{ID: 1, Parameters: []check.Role{check.Value, check.Value}},
			Plan:      "(.seq (.atom (.fresh " + regA + ")) (.seq (.atom (.fresh " + regD + ")) (.seq (.atom (.access " + regA + " .direct [] false)) (.seq (.atom (.access " + regD + " .direct [] false)) (.atom (.fresh " + regA + "))))))",
		}},
	}
	if Replay(ctx, eBadDiv, frontend.Artifact{LeanSProg: divAST}) == nil {
		t.Fatal("kernel accepted unguarded variable division")
	}

	// Adversarial mutation 11: bound method callback capturing a Role 1 (private/confined) receiver.
	mcFuncAST := "⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.extCallStmt 90 (.cons (.methodCallback " + regP + " 10 ⟨1,[1],false⟩) 10 .nil)) .nil)⟩"
	eBadMethodCB := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: sig,
			Plan:      "(.seq (.atom (.fresh " + regP + ")) (.seq (.atom (.alias " + regP + " " + regP + ")) (.atom (.borrow " + regP + "))))",
		}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID: 90,
			Arguments:  []check.Role{check.Callback},
			Callbacks:  []check.Signature{sig},
			FuncIndex:  0,
		}},
	}
	if ReplayWithOptions(ctx, eBadMethodCB, frontend.Artifact{
		LeanSProg:      "⟨[" + mcFuncAST + "],[⟨90,[.callback],false,[],false⟩]⟩",
		FuncASTs:       []string{mcFuncAST},
		BoundariesLean: "[⟨90,[.callback],false,[],false⟩]",
	}, ReplayOptions{UseCache: false}) == nil {
		t.Fatal("kernel accepted bound method callback capturing a private/confined receiver")
	}

	// Adversarial mutation 12: nested extCallExpr invoking a fallible boundary without error check.
	fallibleExprAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.varInit " + regF + " (.pure (.extCallExpr 88 (.cons .zeroLit 10 .nil) 1))) .nil)⟩],[⟨88,[.data],false,[.fallibleHandle,.errVal],false⟩]⟩"
	eBadFallibleExpr := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: check.Signature{ID: 1},
			Plan:      "(.atom (.fresh " + regF + "))",
		}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID:  88,
			Arguments:   []check.Role{check.Value},
			ReturnRoles: []check.Role{check.Private},
		}},
	}
	if Replay(ctx, eBadFallibleExpr, frontend.Artifact{LeanSProg: fallibleExprAST}) == nil {
		t.Fatal("kernel accepted fallible external call nested in expression")
	}

	// Adversarial mutation 13: use-after-move on linear channel transfer (ch <- buf; len(buf)).
	regBuf := "⟨5,2,⟨.buffer,(.atom 2)⟩⟩"
	regCh := "⟨6,2,⟨.channel,(.atom 2)⟩⟩"
	uamAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.varInit " + regCh + " (.allocMake .zeroLit)) (.cons (.varInit " + regBuf + " (.allocMake .zeroLit)) (.cons (.sendMove " + regCh + " " + regBuf + ") (.cons (.varInit " + regA + " (.pure (.lenOf " + regBuf + "))) .nil))))⟩],[]⟩"
	eBadUAM := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: check.Signature{ID: 1},
			Plan:      "(.seq (.atom (.fresh " + regCh + ")) (.seq (.atom (.fresh " + regBuf + ")) (.seq (.atom (.move " + regCh + " " + regBuf + ")) (.seq (.atom (.access " + regBuf + " .length [] false)) (.atom (.fresh " + regA + "))))))",
		}},
	}
	if Replay(ctx, eBadUAM, frontend.Artifact{LeanSProg: uamAST}) == nil {
		t.Fatal("kernel accepted use-after-move after linear channel send")
	}

	// Adversarial mutation 14: moving a borrowed parameter across a linear channel.
	moveParamAST := "⟨[⟨⟨1,[2,1],false⟩,[" + regCh + "," + regBuf + "],(.cons (.sendMove " + regCh + " " + regBuf + ") .nil)⟩],[]⟩"
	eBadMoveParam := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: check.Signature{ID: 1, Parameters: []check.Role{check.Channel, check.Private}},
			Plan:      "(.seq (.atom (.fresh " + regCh + ")) (.seq (.atom (.fresh " + regBuf + ")) (.seq (.atom (.alias " + regBuf + " " + regBuf + ")) (.atom (.move " + regCh + " " + regBuf + ")))))",
		}},
	}
	if Replay(ctx, eBadMoveParam, frontend.Artifact{LeanSProg: moveParamAST}) == nil {
		t.Fatal("kernel accepted moving a borrowed parameter")
	}

	// Adversarial mutation 15: transferOut (.move external arg) on a borrowed parameter.
	moveExtAST := "⟨[⟨⟨1,[1],false⟩,[" + regBuf + "],(.cons (.extCallStmt 91 (.cons (.varRead " + regBuf + ") 10 .nil)) .nil)⟩],[⟨91,[.move],false,[],false⟩]⟩"
	eBadMoveExt := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: check.Signature{ID: 1, Parameters: []check.Role{check.Private}},
			Plan:      "(.seq (.atom (.fresh " + regBuf + ")) (.seq (.atom (.alias " + regBuf + " " + regBuf + ")) (.atom (.transferOut " + regBuf + "))))",
		}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID: 91,
			Arguments:  []check.Role{check.Private},
		}},
	}
	if Replay(ctx, eBadMoveExt, frontend.Artifact{LeanSProg: moveExtAST}) == nil {
		t.Fatal("kernel accepted external move transfer on borrowed parameter")
	}

	// Adversarial mutation 16: closure callback capturing a Role-1 (private) register.
	badClosureAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.extCallStmt 90 (.cons (.closureCallback [" + regP + "] ⟨1,[1],false⟩) 10 .nil)) .nil)⟩],[⟨90,[.callback],false,[],false⟩]⟩"
	eBadClosure := check.Evidence{
		Functions: []check.Function{{
			Name:      "f",
			Signature: sig,
			Plan:      "(.seq (.atom (.fresh " + regP + ")) (.atom (.alias " + regP + " " + regP + ")))",
		}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID: 90,
			Arguments:  []check.Role{check.Callback},
			Callbacks:  []check.Signature{sig},
		}},
	}
	if Replay(ctx, eBadClosure, frontend.Artifact{LeanSProg: badClosureAST}) == nil {
		t.Fatal("kernel accepted closure capturing a private handle")
	}
}
