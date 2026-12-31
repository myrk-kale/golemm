// Package lean replays freshly reconstructed effect plans and validates
// front-end translation fidelity inside the pinned Lean kernel.
package lean

import (
	"bytes"
	"context"
	"crypto/sha256"
	"embed"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/myrk-kale/golemm/internal/check"
	"github.com/myrk-kale/golemm/internal/frontend"
)

//go:embed Golemm/*.lean lean-toolchain
var files embed.FS

const Version = "4.14.0"

func theory() string {
	var b strings.Builder
	b.WriteString("import Std\n")
	// One input unit avoids loading unchecked local .olean files or plugins.
	for _, name := range []string{"Model", "Preservation", "Access", "Trace", "Safety", "Regions", "Control", "Replay", "Frontend"} {
		data, err := files.ReadFile("Golemm/" + name + ".lean")
		if err != nil {
			panic(err)
		}
		for line := range strings.SplitSeq(string(data), "\n") {
			if !strings.HasPrefix(line, "import ") {
				b.WriteString(line)
				b.WriteByte('\n')
			}
		}
	}
	return b.String()
}

func TheoryID() string { return fmt.Sprintf("%x", sha256.Sum256([]byte(theory()))) }

func roles(xs []check.Role) string {
	parts := make([]string, len(xs))
	for i, r := range xs {
		parts[i] = fmt.Sprint(int(r))
	}
	return "[" + strings.Join(parts, ",") + "]"
}

func signature(s check.Signature) string {
	return fmt.Sprintf("⟨%d,%s,%t⟩", s.ID, roles(s.Parameters), s.Returns)
}

func extSite(x check.ExternalCall) string {
	cbs := make([]string, len(x.Callbacks))
	for i, cb := range x.Callbacks {
		cbs[i] = signature(cb)
	}
	return fmt.Sprintf("⟨%d,%s,%s,[%s],%t⟩",
		x.BoundaryID, roles(x.Arguments), roles(x.ReturnRoles), strings.Join(cbs, ","), x.Spawn)
}

// Only pass evidence and AST rebuilt from the package, never deserialized plans.
func program(e check.Evidence, fe frontend.Artifact) string {
	var b strings.Builder
	b.WriteString(theory())
	b.WriteString("\nnamespace Golemm.Frontend\nset_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\n")
	fmt.Fprintf(&b, "def frontendProg : SProg := %s\n", fe.LeanSProg)

	plans := make([]string, len(e.Functions))
	for i, f := range e.Functions {
		plans[i] = f.Plan
	}
	sites := make([]string, len(e.Calls))
	for i, a := range e.Calls {
		sites[i] = fmt.Sprintf("⟨%s,%s,%t⟩", signature(a.Callee), roles(a.Arguments), a.Spawn)
	}
	exts := make([]string, len(e.ExternalCalls))
	for i, x := range e.ExternalCalls {
		exts[i] = extSite(x)
	}
	fmt.Fprintf(&b, "def expectedPlans : List Golemm.Replay.Plan := [%s]\n", strings.Join(plans, ","))
	fmt.Fprintf(&b, "def expectedCalls : List Golemm.Replay.Site := [%s]\n", strings.Join(sites, ","))
	fmt.Fprintf(&b, "def expectedExts : List ExtSite := [%s]\n", strings.Join(exts, ","))
	b.WriteString(`theorem verified0 :
    (∀ pl ∈ expectedPlans, Golemm.Replay.Safe pl) ∧
    Golemm.Replay.Closed (progSigs frontendProg) expectedCalls ∧
    BoundarySafe (progSigs frontendProg) frontendProg.boundaries expectedExts ∧
    expectedPlans = frontendProg.funcs.map (lowerFunc frontendProg.boundaries) ∧
    expectedCalls = lowerCalls frontendProg ∧
    expectedExts = lowerExtCalls frontendProg :=
  translation_valid frontendProg expectedPlans expectedCalls expectedExts (by decide)
#print axioms verified0
end Golemm.Frontend
`)
	return b.String()
}

func audit(output string, count int) error {
	if count == 0 {
		return fmt.Errorf("missing proof obligations")
	}
	n := 0
	for line := range strings.Lines(output) {
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		if line == fmt.Sprintf("'Golemm.Frontend.verified%d' does not depend on any axioms", n) {
			n++
			continue
		}
		pre := fmt.Sprintf("'Golemm.Frontend.verified%d' depends on axioms: [", n)
		if !strings.HasPrefix(line, pre) || !strings.HasSuffix(line, "]") {
			return fmt.Errorf("unexpected Lean result: %.400s", line)
		}
		for _, ax := range strings.Split(strings.TrimSuffix(strings.TrimPrefix(line, pre), "]"), ",") {
			switch strings.TrimSpace(ax) {
			case "propext", "Classical.choice", "Quot.sound":
			default:
				return fmt.Errorf("unapproved axiom %q", ax)
			}
		}
		n++
	}
	if n != count {
		return fmt.Errorf("expected %d proofs, received %d", count, n)
	}
	return nil
}

func Replay(ctx context.Context, e check.Evidence, fe frontend.Artifact) error {
	if len(e.Functions) == 0 || fe.LeanSProg == "" {
		return fmt.Errorf("missing proof obligations")
	}
	dir, err := os.MkdirTemp("", "golemm-lean-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	pin, err := files.ReadFile("lean-toolchain")
	if err != nil {
		return err
	}
	if err = os.WriteFile(filepath.Join(dir, "lean-toolchain"), pin, 0600); err != nil {
		return err
	}
	run := func(input string, args ...string) (string, error) {
		cmd := exec.CommandContext(ctx, "lean", args...)
		cmd.Dir = dir
		for _, s := range os.Environ() {
			if !strings.HasPrefix(s, "LEAN_") && !strings.HasPrefix(s, "ELAN_TOOLCHAIN=") {
				cmd.Env = append(cmd.Env, s)
			}
		}
		cmd.Stdin = strings.NewReader(input)
		var stdout, stderr bytes.Buffer
		cmd.Stdout = &stdout
		cmd.Stderr = &stderr
		if err := cmd.Run(); err != nil {
			if ctx.Err() != nil {
				return "", ctx.Err()
			}
			return "", fmt.Errorf("Lean %s: %w: %.1200s %.600s", Version, err, stdout.String(), stderr.String())
		}
		return stdout.String(), nil
	}
	version, err := run("", "--version")
	if err != nil {
		return err
	}
	if !strings.HasPrefix(version, "Lean (version "+Version+",") {
		return fmt.Errorf("Lean %s required, got %.120s", Version, version)
	}
	result, err := run(program(e, fe), "--trust=0", "-j2", "-DwarningAsError=true", "--stdin")
	if err != nil {
		return err
	}
	return audit(result, 1)
}
