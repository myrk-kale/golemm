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
	validPlan := "(.atom (.fresh " + regP + "))"
	validAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],.nil⟩],[]⟩"

	e := check.Evidence{Functions: []check.Function{{Name: "f", Signature: sig, Plan: validPlan}}}
	fe := frontend.Artifact{LeanSProg: validAST}
	if err := Replay(ctx, e, fe); err != nil {
		t.Fatalf("valid baseline rejected: %v", err)
	}

	// Adversarial mutation 1: analyzer falsely drops Spawn=true on a go f(p) statement.
	// The independent frontend AST still records (.goCall ...), so Lean must reject.
	goAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.goCall ⟨1,[1],false⟩ [⟨(.varRead " + regP + "),10⟩]) .nil)⟩],[]⟩"
	eSpoofedSync := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: sig, Plan: validPlan}},
		Calls:     []check.Call{{Callee: sig, Arguments: sig.Parameters, Spawn: false}},
	}
	if Replay(ctx, eSpoofedSync, frontend.Artifact{LeanSProg: goAST}) == nil {
		t.Fatal("kernel accepted spoofed synchronous call for a go statement in AST")
	}

	// Adversarial mutation 2: analyzer omits an uninitialized dereference from its Plan,
	// while the frontend AST contains (.deref ...).
	derefAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.assignLVal (.deref " + regP + " []) .zeroLit) .nil)⟩],[]⟩"
	eOmittedDeref := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: ".done"}},
	}
	if Replay(ctx, eOmittedDeref, frontend.Artifact{LeanSProg: derefAST}) == nil {
		t.Fatal("kernel accepted plan that omitted dereference present in frontend AST")
	}

	// Adversarial mutation 3: external call in AST tries to pass a private handle across `go`
	// even if a corrupted boundary declares allowSpawn = true.
	goExtAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.goExtCall 77 [⟨(.varRead " + regP + "),20⟩]) .nil)⟩],[⟨77,[.borrow],false,[],true⟩]⟩"
	eGoExt := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: sig, Plan: "(.seq (.atom (.fresh " + regP + ")) (.atom (.alias " + regP + " ⟨20,2,⟨.cell,(.atom 2)⟩⟩)))"}},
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
	extAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.extCallStmt 55 [⟨.zeroLit,30⟩]) .nil)⟩],[⟨55,[.data],false,[],false⟩]⟩"
	eOmittedExt := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: ".done"}},
	}
	if Replay(ctx, eOmittedExt, frontend.Artifact{LeanSProg: extAST}) == nil {
		t.Fatal("kernel accepted evidence that omitted an external call present in AST")
	}

	// Adversarial mutation 5: fallible handle used before err == nil check.
	// Lean derives fallible status directly from Boundary 88 (.fallibleHandle, .errVal),
	// so even if a rogue analyzer forges (.fresh regF) immediately, Lean must reject.
	fallibleAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.multiAssign [some " + regF + ",some " + regErr + "] (.extCall 88 [⟨.zeroLit,10⟩])) (.cons (.deferExtCall 89 [⟨(.varRead " + regF + "),20⟩]) .nil))⟩],[⟨88,[.data],false,[.fallibleHandle,.errVal],false⟩,⟨89,[.borrow],false,[.errVal],false⟩]⟩"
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
	cbAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.extCallStmt 90 [⟨(.funcRef ⟨99,[],false⟩),10⟩]) .nil)⟩],[⟨90,[.callback],false,[],false⟩]⟩"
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
	deferExtAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.deferExtCall 55 [⟨.zeroLit,30⟩]) .nil)⟩],[⟨55,[.data],false,[],false⟩]⟩"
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
	goReadAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.goExtCall 78 [⟨(.varRead " + regP + "),20⟩]) .nil)⟩],[⟨78,[.read],false,[],true⟩]⟩"
	eGoRead := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: sig, Plan: "(.seq (.atom (.fresh " + regP + ")) (.atom (.alias " + regP + " ⟨9223372036854775828,2,⟨.cell,(.atom 2)⟩⟩)))"}},
		ExternalCalls: []check.ExternalCall{{
			BoundaryID: 78,
			Arguments:  []check.Role{check.Private},
			Spawn:      true,
		}},
	}
	if Replay(ctx, eGoRead, frontend.Artifact{LeanSProg: goReadAST}) == nil {
		t.Fatal("kernel accepted read-mode private handle crossing go boundary")
	}
}
