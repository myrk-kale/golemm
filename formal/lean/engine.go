// Package lean replays freshly reconstructed effect plans in the pinned kernel.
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
)

//go:embed Golemm/*.lean lean-toolchain
var files embed.FS

const Version = "4.14.0"

func theory() string {
	var b strings.Builder
	b.WriteString("import Std\n")
	// One input unit avoids loading unchecked local .olean files or plugins.
	for _, name := range []string{"Model", "Preservation", "Access", "Trace", "Safety", "Regions", "Control", "Replay"} {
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

// Only pass evidence rebuilt from the package, never deserialized plans.
func program(e check.Evidence) string {
	var b strings.Builder
	b.WriteString(theory())
	b.WriteString("\nnamespace Golemm.Replay\nset_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\n")
	for i, f := range e.Functions {
		fmt.Fprintf(&b, "def input%d : Plan := %s\ntheorem verified%d : Safe input%d := certified input%d (by decide)\n#print axioms verified%d\n", i, f.Plan, i, i, i, i)
	}
	var defs, sites []string
	for _, f := range e.Functions {
		defs = append(defs, signature(f.Signature))
	}
	for _, a := range e.Calls {
		sites = append(sites, fmt.Sprintf("⟨%s,%s,%t⟩", signature(a.Callee), roles(a.Arguments), a.Spawn))
	}
	fmt.Fprintf(&b, "def signatures : List Signature := [%s]\ndef sites : List Site := [%s]\ntheorem verified%d : Closed signatures sites := linkage signatures sites (by decide)\n#print axioms verified%d\n", strings.Join(defs, ","), strings.Join(sites, ","), len(defs), len(defs))
	b.WriteString("end Golemm.Replay\n")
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
		if line == fmt.Sprintf("'Golemm.Replay.verified%d' does not depend on any axioms", n) {
			n++
			continue
		}
		pre := fmt.Sprintf("'Golemm.Replay.verified%d' depends on axioms: [", n)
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

func Replay(ctx context.Context, e check.Evidence) error {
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
	result, err := run(program(e), "--trust=0", "-j2", "-DwarningAsError=true", "--stdin")
	if err != nil {
		return err
	}
	return audit(result, len(e.Functions)+1)
}
