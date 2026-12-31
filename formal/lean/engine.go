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
	"runtime"
	"strings"
	"sync"

	"github.com/myrk-kale/golemm/internal/check"
	"github.com/myrk-kale/golemm/internal/frontend"
)

//go:embed Golemm/*.lean lean-toolchain
var files embed.FS

const Version = "4.14.0"

// ReplayOptions controls theory/proof caching and parallel sharding.
// UseCache must always be false for `golemm verify` so verification never
// trusts pre-existing cached .olean or proof marker files.
type ReplayOptions struct {
	UseCache bool
	Workers  int
	CacheDir string
}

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
func program(e check.Evidence, fe frontend.Artifact, useImport bool) string {
	var b strings.Builder
	if useImport {
		b.WriteString("import GolemmTheory\n")
	} else {
		b.WriteString(theory())
	}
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

type funcShard struct {
	ast      string
	sig      string
	plan     string
	calls    string
	exts     string
	cacheKey string
}

func shardProgram(allSigsLean, boundariesLean string, batch []funcShard) string {
	var b strings.Builder
	b.WriteString("import GolemmTheory\n")
	b.WriteString("namespace Golemm.Frontend\nset_option maxRecDepth 4096\nset_option maxHeartbeats 8000000\n")
	fmt.Fprintf(&b, "def allSigs : List Golemm.Replay.Signature := %s\n", allSigsLean)
	fmt.Fprintf(&b, "def allBoundaries : List Boundary := %s\n", boundariesLean)
	for k, item := range batch {
		fmt.Fprintf(&b, "def func_%d : SFunc := %s\n", k, item.ast)
		fmt.Fprintf(&b, "def plan_%d : Golemm.Replay.Plan := %s\n", k, item.plan)
		fmt.Fprintf(&b, "def calls_%d : List Golemm.Replay.Site := %s\n", k, item.calls)
		fmt.Fprintf(&b, "def exts_%d : List ExtSite := %s\n", k, item.exts)
		fmt.Fprintf(&b, `theorem verified%d :
    (func_%d.sig ∈ allSigs ∧
     Golemm.Replay.Safe plan_%d ∧
     Golemm.Replay.Closed allSigs calls_%d ∧
     BoundarySafe allSigs allBoundaries exts_%d ∧
     plan_%d = lowerFunc allBoundaries func_%d ∧
     calls_%d = lowerStmtCalls func_%d.body ∧
     exts_%d = lowerStmtExtCalls func_%d.body) ∧
    func_%d.sig = %s :=
  ⟨func_translation_valid allSigs allBoundaries func_%d plan_%d calls_%d exts_%d (by decide), rfl⟩
#print axioms verified%d
`, k, k, k, k, k, k, k, k, k, k, k, k, item.sig, k, k, k, k, k)
	}
	b.WriteString("end Golemm.Frontend\n")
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

func resolveCacheDir(override string) (string, error) {
	if override != "" {
		return override, nil
	}
	if env := os.Getenv("GOLEMM_CACHE_DIR"); env != "" {
		return env, nil
	}
	base, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(base, "golemm"), nil
}

func runLean(ctx context.Context, workDir, leanPath, input string, args ...string) (string, error) {
	cmd := exec.CommandContext(ctx, "lean", args...)
	cmd.Dir = workDir
	for _, s := range os.Environ() {
		if !strings.HasPrefix(s, "LEAN_") && !strings.HasPrefix(s, "ELAN_TOOLCHAIN=") {
			cmd.Env = append(cmd.Env, s)
		}
	}
	if leanPath != "" {
		cmd.Env = append(cmd.Env, "LEAN_PATH="+leanPath)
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

func checkLeanVersion(ctx context.Context, workDir string) error {
	version, err := runLean(ctx, workDir, "", "", "--version")
	if err != nil {
		return err
	}
	if !strings.HasPrefix(version, "Lean (version "+Version+",") {
		return fmt.Errorf("Lean %s required, got %.120s", Version, version)
	}
	return nil
}

func ensureTheoryOlean(ctx context.Context, useCache bool, cacheOverride string) (string, func(), error) {
	pin, err := files.ReadFile("lean-toolchain")
	if err != nil {
		return "", nil, err
	}
	tid := TheoryID()
	if useCache {
		if baseDir, err := resolveCacheDir(cacheOverride); err == nil {
			tdir := filepath.Join(baseDir, "theory-"+tid)
			if err := os.MkdirAll(tdir, 0700); err == nil {
				oleanPath := filepath.Join(tdir, "GolemmTheory.olean")
				readyPath := filepath.Join(tdir, "GolemmTheory.ready")
				if data, err := os.ReadFile(readyPath); err == nil && strings.TrimSpace(string(data)) == tid {
					if _, err := os.Stat(oleanPath); err == nil {
						return tdir, func() {}, nil
					}
				}
				if err := buildTheoryInto(ctx, tdir, pin, tid); err == nil {
					return tdir, func() {}, nil
				}
			}
		}
	}
	tdir, err := os.MkdirTemp("", "golemm-lean-theory-")
	if err != nil {
		return "", nil, err
	}
	cleanup := func() { _ = os.RemoveAll(tdir) }
	if err := buildTheoryInto(ctx, tdir, pin, tid); err != nil {
		cleanup()
		return "", nil, err
	}
	return tdir, cleanup, nil
}

func buildTheoryInto(ctx context.Context, targetDir string, pin []byte, tid string) error {
	bdir, err := os.MkdirTemp(targetDir, "build-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(bdir)
	if err := os.WriteFile(filepath.Join(bdir, "lean-toolchain"), pin, 0600); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(bdir, "GolemmTheory.lean"), []byte(theory()), 0600); err != nil {
		return err
	}
	if _, err := runLean(ctx, bdir, "", "", "--trust=0", "-j2", "-DwarningAsError=true", "-R", ".", "-o", "GolemmTheory.olean", "GolemmTheory.lean"); err != nil {
		return err
	}
	if err := os.Rename(filepath.Join(bdir, "GolemmTheory.olean"), filepath.Join(targetDir, "GolemmTheory.olean")); err != nil {
		return err
	}
	readyTmp := filepath.Join(bdir, "GolemmTheory.ready")
	if err := os.WriteFile(readyTmp, []byte(tid+"\n"), 0600); err != nil {
		return err
	}
	return os.Rename(readyTmp, filepath.Join(targetDir, "GolemmTheory.ready"))
}

// WarmCache precompiles the embedded Lean theory into the local cache directory.
func WarmCache(ctx context.Context, cacheDir string) error {
	dir, err := os.MkdirTemp("", "golemm-lean-ver-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	pin, err := files.ReadFile("lean-toolchain")
	if err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), pin, 0600); err != nil {
		return err
	}
	if err := checkLeanVersion(ctx, dir); err != nil {
		return err
	}
	_, cleanup, err := ensureTheoryOlean(ctx, true, cacheDir)
	if err != nil {
		return err
	}
	cleanup()
	return nil
}

func Replay(ctx context.Context, e check.Evidence, fe frontend.Artifact) error {
	return ReplayWithOptions(ctx, e, fe, ReplayOptions{UseCache: true})
}

func ReplayWithOptions(ctx context.Context, e check.Evidence, fe frontend.Artifact, opts ReplayOptions) error {
	if len(e.Functions) == 0 || fe.LeanSProg == "" {
		return fmt.Errorf("missing proof obligations")
	}
	workDir, err := os.MkdirTemp("", "golemm-lean-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(workDir)
	pin, err := files.ReadFile("lean-toolchain")
	if err != nil {
		return err
	}
	if err = os.WriteFile(filepath.Join(workDir, "lean-toolchain"), pin, 0600); err != nil {
		return err
	}
	if err := checkLeanVersion(ctx, workDir); err != nil {
		return err
	}
	theoryDir, cleanupTheory, err := ensureTheoryOlean(ctx, opts.UseCache, opts.CacheDir)
	if err != nil {
		return err
	}
	defer cleanupTheory()

	if len(fe.FuncASTs) == len(e.Functions) && fe.BoundariesLean != "" {
		return replaySharded(ctx, workDir, theoryDir, e, fe, opts)
	}
	result, err := runLean(ctx, workDir, theoryDir, program(e, fe, true), "--trust=0", "-j2", "-DwarningAsError=true", "--stdin")
	if err != nil {
		return err
	}
	return audit(result, 1)
}

func replaySharded(ctx context.Context, workDir, theoryDir string, e check.Evidence, fe frontend.Artifact, opts ReplayOptions) error {
	n := len(e.Functions)
	seenIDs := make(map[int]bool, n)
	sigParts := make([]string, n)
	for i, f := range e.Functions {
		if seenIDs[f.Signature.ID] {
			return fmt.Errorf("duplicate function signature ID %d", f.Signature.ID)
		}
		seenIDs[f.Signature.ID] = true
		sigParts[i] = signature(f.Signature)
	}
	allSigsLean := "[" + strings.Join(sigParts, ",") + "]"

	callsByFunc := make([][]string, n)
	for _, a := range e.Calls {
		if a.FuncIndex < 0 || a.FuncIndex >= n {
			return fmt.Errorf("call FuncIndex %d out of range", a.FuncIndex)
		}
		callsByFunc[a.FuncIndex] = append(callsByFunc[a.FuncIndex],
			fmt.Sprintf("⟨%s,%s,%t⟩", signature(a.Callee), roles(a.Arguments), a.Spawn))
	}
	extsByFunc := make([][]string, n)
	for _, x := range e.ExternalCalls {
		if x.FuncIndex < 0 || x.FuncIndex >= n {
			return fmt.Errorf("external call FuncIndex %d out of range", x.FuncIndex)
		}
		extsByFunc[x.FuncIndex] = append(extsByFunc[x.FuncIndex], extSite(x))
	}

	tid := TheoryID()
	var proofCacheDir string
	if opts.UseCache {
		if baseDir, err := resolveCacheDir(opts.CacheDir); err == nil {
			pdir := filepath.Join(baseDir, "proofs-"+tid)
			if err := os.MkdirAll(pdir, 0700); err == nil {
				proofCacheDir = pdir
			}
		}
	}

	var uncached []funcShard
	for i, f := range e.Functions {
		callsLean := "[" + strings.Join(callsByFunc[i], ",") + "]"
		extsLean := "[" + strings.Join(extsByFunc[i], ",") + "]"
		sum := sha256.Sum256([]byte(
			tid + "\n" + allSigsLean + "\n" + fe.BoundariesLean + "\n" +
				fe.FuncASTs[i] + "\n" + sigParts[i] + "\n" + f.Plan + "\n" +
				callsLean + "\n" + extsLean))
		key := fmt.Sprintf("%x", sum)
		if proofCacheDir != "" {
			if _, err := os.Stat(filepath.Join(proofCacheDir, key+".ok")); err == nil {
				continue
			}
		}
		uncached = append(uncached, funcShard{
			ast:      fe.FuncASTs[i],
			sig:      sigParts[i],
			plan:     f.Plan,
			calls:    callsLean,
			exts:     extsLean,
			cacheKey: key,
		})
	}
	if len(uncached) == 0 {
		return nil
	}

	workers := opts.Workers
	if workers <= 0 {
		workers = min(runtime.GOMAXPROCS(0), 4)
	}
	if workers < 1 {
		workers = 1
	}
	if workers > len(uncached) {
		workers = len(uncached)
	}

	batches := make([][]funcShard, workers)
	for i, item := range uncached {
		batches[i%workers] = append(batches[i%workers], item)
	}

	leanThreads := "-j2"
	if workers > 1 {
		leanThreads = "-j1"
	}

	batchCtx, cancel := context.WithCancel(ctx)
	defer cancel()

	var wg sync.WaitGroup
	var mu sync.Mutex
	var firstErr error
	for _, batch := range batches {
		if len(batch) == 0 {
			continue
		}
		wg.Add(1)
		go func(b []funcShard) {
			defer wg.Done()
			src := shardProgram(allSigsLean, fe.BoundariesLean, b)
			result, err := runLean(batchCtx, workDir, theoryDir, src, "--trust=0", leanThreads, "-DwarningAsError=true", "--stdin")
			if err == nil {
				err = audit(result, len(b))
			}
			if err != nil {
				mu.Lock()
				if firstErr == nil {
					firstErr = err
					cancel()
				}
				mu.Unlock()
				return
			}
			if proofCacheDir != "" {
				for _, item := range b {
					tmp, err := os.CreateTemp(proofCacheDir, "proof-*.tmp")
					if err != nil {
						continue
					}
					tmpName := tmp.Name()
					_, _ = tmp.WriteString("ok\n")
					_ = tmp.Close()
					_ = os.Rename(tmpName, filepath.Join(proofCacheDir, item.cacheKey+".ok"))
				}
			}
		}(batch)
	}
	wg.Wait()
	return firstErr
}
