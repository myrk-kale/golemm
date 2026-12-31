package lean

import (
	"context"
	"testing"
	"time"

	"github.com/myrk-kale/golemm/internal/check"
)

func TestAudit(t *testing.T) {
	const ok = "'Golemm.Replay.verified0' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
	if err := audit(ok, 1); err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{"", ok + ok, ok + "warning", "'Golemm.Replay.verified0' depends on axioms: [sorryAx]", "'Golemm.Replay.verified1' does not depend on any axioms"} {
		if audit(s, 1) == nil {
			t.Fatalf("trusted %q", s)
		}
	}
}

func TestKernelRejectsBadPlans(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Minute)
	defer cancel()
	sig := check.Signature{ID: 1, Parameters: []check.Role{check.Private}}
	e := check.Evidence{Functions: []check.Function{{Name: "f", Signature: sig, Plan: ".done"}}}
	if err := Replay(ctx, e); err != nil {
		t.Fatal(err)
	}
	e.Calls = []check.Call{{Callee: sig, Arguments: sig.Parameters, Spawn: true}}
	if Replay(ctx, e) == nil {
		t.Fatal("kernel accepted transfer of a private pointer")
	}
	e.Calls = nil
	e.Functions[0].Plan = "(.access ⟨0,1,⟨.cell,(.atom 2)⟩⟩ .direct [] true)"
	if Replay(ctx, e) == nil {
		t.Fatal("kernel accepted a use without initialization")
	}
}
