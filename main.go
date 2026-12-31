// Command golemm checks a closed Go package and replays its safety obligations.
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
)

const usage = `golemm — static verification for a closed subset of Go

  golemm check  [-target os/arch] [-o report.json] DIRECTORY
  golemm verify [-target os/arch] -cert report.json DIRECTORY
  golemm version

check writes a certificate to stdout by default. verify regenerates the
certificate from source before replay. Both require Lean 4.14.0.
Exit status: 0 accepted, 1 outside subset, 2 usage or inconclusive.
`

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
	var dest string
	if verify {
		flags.StringVar(&dest, "cert", "", "certificate to verify")
	} else {
		flags.StringVar(&dest, "o", "", "new certificate file")
	}
	if err := flags.Parse(args[1:]); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if flags.NArg() != 1 || verify && dest == "" {
		flags.Usage()
		return 2
	}
	if err := analyze(flags.Arg(0), *target, dest, verify, out, diag); err != nil {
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

type certificate struct {
	check.Evidence
	Lean         string
	TheorySHA256 string
}

func encode(e check.Evidence) ([]byte, error) {
	data, err := json.MarshalIndent(certificate{e, lean.Version, lean.TheoryID()}, "", "  ")
	return append(data, '\n'), err
}

func analyze(dir, target, dest string, verify bool, out, diag io.Writer) error {
	e, err := check.Analyze(dir, target)
	if err != nil {
		return err
	}
	data, err := encode(e)
	if err != nil {
		return err
	}
	if verify {
		f, err := os.Open(dest)
		if err != nil {
			return err
		}
		defer f.Close()
		st, err := f.Stat()
		if err != nil {
			return err
		}
		if !st.Mode().IsRegular() || st.Size() != int64(len(data)) {
			return errors.New("certificate is not an exact match")
		}
		got, err := io.ReadAll(io.LimitReader(f, int64(len(data))+1))
		if err != nil {
			return err
		}
		if !bytes.Equal(data, got) {
			return errors.New("certificate differs from reconstructed program")
		}
	}
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	if err := lean.Replay(ctx, e); err != nil {
		return err
	}
	// Never publish a positive answer for files changed during proof checking.
	again, err := check.Analyze(dir, target)
	if err != nil {
		return fmt.Errorf("source changed during analysis: %v", err)
	}
	now, err := encode(again)
	if err != nil {
		return err
	}
	if !bytes.Equal(data, now) {
		return errors.New("source changed during analysis")
	}
	if !verify {
		if dest == "" {
			if _, err = out.Write(data); err != nil {
				return err
			}
		} else {
			if !strings.HasSuffix(dest, ".json") {
				return errors.New("use a new .json file for the certificate")
			}
			f, err := os.OpenFile(dest, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
			if err != nil {
				return err
			}
			_, writeErr := f.Write(data)
			if err := errors.Join(writeErr, f.Close()); err != nil {
				return err
			}
		}
	}
	_, err = fmt.Fprintf(diag, "ACCEPTED %s %s: %d source(s), %d function proof(s)\n", check.Profile, target, len(e.Sources), len(e.Functions))
	return err
}
