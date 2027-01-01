// Command golemm checks Go application packages under formally verified
// front-end translation and trust-boundary rules, replaying safety obligations in Lean.
package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"runtime"
	"strings"
	"time"

	"github.com/myrk-kale/golemm/formal/lean"
	"github.com/myrk-kale/golemm/internal/check"
	"github.com/myrk-kale/golemm/internal/frontend"
	"github.com/myrk-kale/golemm/internal/loader"
)

const usage = `golemm — static verification for a safe subset of Go with trust boundaries

  golemm check  [-target os/arch] [-boundaries file.json] [-dep-cert cert.json]... [-no-cache] [-j N] [-o report.json] DIRECTORY|./...
  golemm verify [-target os/arch] [-boundaries file.json] [-dep-cert cert.json]... [-j N] -cert report.json DIRECTORY
  golemm boundaries init [-target os/arch] [-o golemm.boundaries.json] DIRECTORY
  golemm cache warm
  golemm version

check writes a certificate to stdout by default (or a JSON array for ./...).
verify regenerates the certificate and independent front-end AST from source
before fresh, uncached Lean replay. If golemm.boundaries.json exists in
DIRECTORY, it is loaded automatically unless -boundaries is provided.
Imported packages containing golemm.cert.json are validated automatically.
Exit status: 0 accepted, 1 outside subset, 2 usage or inconclusive.
`

type stringSliceFlag []string

func (s *stringSliceFlag) String() string { return strings.Join(*s, ",") }
func (s *stringSliceFlag) Set(v string) error {
	*s = append(*s, v)
	return nil
}

func main() { os.Exit(run(os.Args[1:], os.Stdout, os.Stderr)) }

func run(args []string, out, diag io.Writer) (status int) {
	defer func() {
		if recover() != nil {
			fmt.Fprintln(diag, "S19: inconclusive: internal analysis failure")
			status = 2
		}
	}()
	if len(args) == 0 {
		fmt.Fprint(diag, usage)
		return 2
	}
	switch args[0] {
	case "help", "--help", "-h":
		fmt.Fprint(out, usage)
		return 0
	case "version", "--version":
		fmt.Fprintf(out, "%s %s lean-%s\n", check.Profile, runtime.Version(), lean.Version)
		return 0
	case "boundaries":
		return runBoundaries(args[1:], out, diag)
	case "cache":
		return runCache(args[1:], diag)
	case "check", "verify":
	default:
		fmt.Fprint(diag, usage)
		return 2
	}
	verify := args[0] == "verify"
	flags := flag.NewFlagSet(args[0], flag.ContinueOnError)
	flags.SetOutput(diag)
	flags.Usage = func() { fmt.Fprint(diag, usage) }
	target := flags.String("target", runtime.GOOS+"/"+runtime.GOARCH, "target os/arch")
	boundaries := flags.String("boundaries", "", "explicit trust-boundary contracts JSON file")
	var depCerts stringSliceFlag
	flags.Var(&depCerts, "dep-cert", "verified dependency certificate JSON file (repeatable)")
	workers := flags.Int("j", 0, "parallel Lean verification workers (0 = auto)")
	var dest string
	var noCache bool
	if verify {
		flags.StringVar(&dest, "cert", "", "certificate to verify")
	} else {
		flags.StringVar(&dest, "o", "", "new certificate file")
		flags.BoolVar(&noCache, "no-cache", false, "disable local .olean and proof caches")
	}
	if err := flags.Parse(args[1:]); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if flags.NArg() != 1 || verify && dest == "" || *workers < 0 {
		flags.Usage()
		return 2
	}
	replayOpts := lean.ReplayOptions{
		UseCache: !verify && !noCache,
		Workers:  *workers,
	}
	if verify {
		return runSingle(flags.Arg(0), *target, *boundaries, depCerts, dest, true, replayOpts, out, diag)
	}
	dirs, err := loader.ExpandTargets(flags.Arg(0))
	if err != nil {
		fmt.Fprintln(diag, "S19: inconclusive:", err)
		return 2
	}
	if len(dirs) == 1 {
		return runSingle(dirs[0], *target, *boundaries, depCerts, dest, false, replayOpts, out, diag)
	}
	if dest != "" {
		fmt.Fprintln(diag, "S19: inconclusive: use a single directory with -o")
		return 2
	}
	return runMulti(dirs, *target, *boundaries, depCerts, replayOpts, out, diag)
}

func runBoundaries(args []string, out, diag io.Writer) int {
	if len(args) == 0 || args[0] != "init" {
		fmt.Fprint(diag, usage)
		return 2
	}
	flags := flag.NewFlagSet("boundaries init", flag.ContinueOnError)
	flags.SetOutput(diag)
	flags.Usage = func() { fmt.Fprint(diag, usage) }
	target := flags.String("target", runtime.GOOS+"/"+runtime.GOARCH, "target os/arch")
	dest := flags.String("o", "", "output manifest file (stdout if omitted)")
	if err := flags.Parse(args[1:]); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if flags.NArg() != 1 {
		flags.Usage()
		return 2
	}
	data, count, err := loader.ScaffoldBoundaries(flags.Arg(0), *target, loader.Options{BoundaryFile: *dest})
	if err != nil {
		fmt.Fprintln(diag, "S19: inconclusive:", err)
		return 2
	}
	if *dest == "" {
		if _, err := out.Write(data); err != nil {
			fmt.Fprintln(diag, "S19: inconclusive:", err)
			return 2
		}
	} else {
		if !strings.HasSuffix(*dest, ".json") {
			fmt.Fprintln(diag, "S19: inconclusive: use a new .json file for the manifest")
			return 2
		}
		f, err := os.OpenFile(*dest, os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0600)
		if err != nil {
			fmt.Fprintln(diag, "S19: inconclusive:", err)
			return 2
		}
		_, writeErr := f.Write(data)
		if err := errors.Join(writeErr, f.Close()); err != nil {
			fmt.Fprintln(diag, "S19: inconclusive:", err)
			return 2
		}
	}
	fmt.Fprintf(diag, "SCAFFOLDED %d new entry/entries (review_required: true)\n", count)
	return 0
}

func runCache(args []string, diag io.Writer) int {
	if len(args) != 1 || args[0] != "warm" {
		fmt.Fprint(diag, usage)
		return 2
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	if err := lean.WarmCache(ctx, ""); err != nil {
		fmt.Fprintln(diag, "S19: inconclusive:", err)
		return 2
	}
	fmt.Fprintf(diag, "WARMED Lean %s theory cache (%s)\n", lean.Version, lean.TheoryID()[:12])
	return 0
}

func runSingle(dir, target, boundaries string, depCerts []string, dest string, verify bool, opts lean.ReplayOptions, out, diag io.Writer) int {
	if _, err := analyze(dir, target, boundaries, depCerts, dest, verify, opts, out, diag); err != nil {
		var violation check.Diagnostic
		if errors.As(err, &violation) {
			fmt.Fprintln(diag, err)
			return 1
		}
		fmt.Fprintln(diag, "S19: inconclusive:", err)
		return 2
	}
	return 0
}

func runMulti(dirs []string, target, boundaries string, depCerts []string, opts lean.ReplayOptions, out, diag io.Writer) int {
	var certs [][]byte
	worst := 0
	for _, dir := range dirs {
		data, err := analyze(dir, target, boundaries, depCerts, "", false, opts, io.Discard, diag)
		if err != nil {
			var violation check.Diagnostic
			if errors.As(err, &violation) {
				fmt.Fprintf(diag, "%s: %s\n", dir, err)
				if worst < 1 {
					worst = 1
				}
			} else {
				fmt.Fprintf(diag, "%s: S19: inconclusive: %v\n", dir, err)
				worst = 2
			}
			continue
		}
		certs = append(certs, bytes.TrimSpace(data))
	}
	if worst != 0 {
		return worst
	}
	var buf bytes.Buffer
	buf.WriteString("[\n")
	for i, c := range certs {
		if i > 0 {
			buf.WriteString(",\n")
		}
		buf.Write(c)
	}
	buf.WriteString("\n]\n")
	if _, err := out.Write(buf.Bytes()); err != nil {
		fmt.Fprintln(diag, "S19: inconclusive:", err)
		return 2
	}
	fmt.Fprintf(diag, "ACCEPTED %d package(s)\n", len(certs))
	return 0
}

type certificate struct {
	check.Evidence
	FrontendSHA256 string
	Lean           string
	TheorySHA256   string
}

func encode(e check.Evidence, frontendSHA string) ([]byte, error) {
	data, err := json.MarshalIndent(certificate{
		Evidence:       e,
		FrontendSHA256: frontendSHA,
		Lean:           lean.Version,
		TheorySHA256:   lean.TheoryID(),
	}, "", "  ")
	return append(data, '\n'), err
}

func snapshot(dir, target, boundaries string, depCerts []string) (check.Evidence, frontend.Artifact, error) {
	prog, err := loader.Load(dir, target, loader.Options{
		BoundaryFile:         boundaries,
		DepCerts:             depCerts,
		ExpectedProfile:      check.Profile,
		ExpectedLeanVersion:  lean.Version,
		ExpectedTheorySHA256: lean.TheoryID(),
	})
	if err != nil {
		return check.Evidence{}, frontend.Artifact{}, err
	}
	e, err := check.AnalyzeProgram(prog)
	if err != nil {
		return check.Evidence{}, frontend.Artifact{}, err
	}
	fe, err := frontend.Build(prog)
	if err != nil {
		return check.Evidence{}, frontend.Artifact{}, err
	}
	return e, fe, nil
}

func analyze(dir, target, boundaries string, depCerts []string, dest string, verify bool, opts lean.ReplayOptions, out, diag io.Writer) ([]byte, error) {
	e, fe, err := snapshot(dir, target, boundaries, depCerts)
	if err != nil {
		return nil, err
	}
	data, err := encode(e, fe.SHA256)
	if err != nil {
		return nil, err
	}
	if verify {
		f, err := os.Open(dest)
		if err != nil {
			return nil, err
		}
		defer f.Close()
		st, err := f.Stat()
		if err != nil {
			return nil, err
		}
		if !st.Mode().IsRegular() || st.Size() != int64(len(data)) {
			return nil, errors.New("certificate is not an exact match")
		}
		got, err := io.ReadAll(io.LimitReader(f, int64(len(data))+1))
		if err != nil {
			return nil, err
		}
		if !bytes.Equal(data, got) {
			return nil, errors.New("certificate differs from reconstructed program")
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	if err := lean.ReplayWithOptions(ctx, e, fe, opts); err != nil {
		return nil, err
	}
	// Never publish a positive answer for files changed during proof checking.
	again, feAgain, err := snapshot(dir, target, boundaries, depCerts)
	if err != nil {
		return nil, fmt.Errorf("source changed during analysis: %v", err)
	}
	now, err := encode(again, feAgain.SHA256)
	if err != nil {
		return nil, err
	}
	if !bytes.Equal(data, now) {
		return nil, errors.New("source changed during analysis")
	}
	if !verify {
		if dest == "" {
			if _, err = out.Write(data); err != nil {
				return nil, err
			}
		} else {
			if !strings.HasSuffix(dest, ".json") {
				return nil, errors.New("use a new .json file for the certificate")
			}
			f, err := os.OpenFile(dest, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
			if err != nil {
				return nil, err
			}
			_, writeErr := f.Write(data)
			if err := errors.Join(writeErr, f.Close()); err != nil {
				return nil, err
			}
		}
	}
	if len(e.Dependencies) > 0 {
		_, err = fmt.Fprintf(diag, "ACCEPTED %s %s: %d source(s), %d function proof(s), %d trusted dep(s)\n",
			check.Profile, target, len(e.Sources), len(e.Functions), len(e.Dependencies))
	} else {
		_, err = fmt.Fprintf(diag, "ACCEPTED %s %s: %d source(s), %d function proof(s)\n",
			check.Profile, target, len(e.Sources), len(e.Functions))
	}
	return data, err
}
