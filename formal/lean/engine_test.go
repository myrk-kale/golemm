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
	validPlan := "(.atom (.fresh " + regP + "))"
	validAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],.nil⟩],[]⟩"

	e := check.Evidence{Functions: []check.Function{{Name: "f", Signature: sig, Plan: validPlan}}}
	fe := frontend.Artifact{LeanSProg: validAST}
	if err := Replay(ctx, e, fe); err != nil {
		t.Fatalf("valid baseline rejected: %v", err)
	}

	// Adversarial mutation 1: analyzer falsely drops Spawn=true on a go f(p) statement.
	// The independent frontend AST still records (.goCall ...), so Lean must reject!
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
	goExtAST := "⟨[⟨⟨1,[1],false⟩,[" + regP + "],(.cons (.goExtCall 77 [⟨(.varRead " + regP + "),20⟩]) .nil)⟩],[⟨77,[.borrow],false,.none,true⟩]⟩"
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
	extAST := "⟨[⟨⟨1,[],false⟩,[],(.cons (.extCallStmt 55 [⟨.zeroLit,30⟩]) .nil)⟩],[⟨55,[.data],false,.none,false⟩]⟩"
	eOmittedExt := check.Evidence{
		Functions: []check.Function{{Name: "f", Signature: check.Signature{ID: 1}, Plan: ".done"}},
	}
	if Replay(ctx, eOmittedExt, frontend.Artifact{LeanSProg: extAST}) == nil {
		t.Fatal("kernel accepted evidence that omitted an external call present in AST")
	}
}
