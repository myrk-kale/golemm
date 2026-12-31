![golemm — a stone guardian fitting a keystone into a bridge](docs/assets/golemm.png)

[![CI](https://github.com/myrk-kale/golemm/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/myrk-kale/golemm/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache_2.0-08605e)](LICENSE)
[![Go 1.26](https://img.shields.io/badge/Go-1.26-007d9c)](go.mod)
[![Lean 4.14.0](https://img.shields.io/badge/Lean-4.14.0-354d61)](formal/lean/lean-toolchain)

**golemm checks a small, concurrent subset of Go and emits a certificate you can replay with Lean.** It works on ordinary `.go` files. Checking a package never runs the program.

[Language reference](docs/subset.md) · [What the proof covers](docs/verification.md) · [Research](docs/research/README.md) · [Português](docs/research/subset.pt-BR.md)

## What gets caught?

A bounds check expires when the slice changes.

~~~go
func update(s []int, i int) {
    if 0 <= i && i < len(s) {
        s = make([]int, 0)
        s[i] = 42
    }
}
~~~

golemm rejects the write with `S15`. The previous guard described the old slice. The checker also tracks changes to the index and checks code in uncalled functions and unreachable branches.

The concurrency rule is equally strict. A goroutine can own mutable pointers, slices and maps. It can pass a copy of the data to another goroutine. Only channels can cross that boundary by reference.

~~~go
package main

func square(n int, out chan int) {
    out <- n * n
}

func main() {
    out := make(chan int, 1)
    p := new(int)
    *p = 7
    go square(*p, out)
    result := <-out
    *p = result
}
~~~

Passing `*p` copies the integer. Changing the worker to take `p *int` and launching it with `go square(p, out)` would fail rule S14.

## Try it locally

Use Go 1.26.x and [Elan](https://github.com/leanprover/elan) on Linux amd64, Linux arm64 or macOS arm64. The Lean toolchain is pinned. Z3 and Python are only needed to reproduce the research checks.

~~~sh
git clone https://github.com/myrk-kale/golemm.git
cd golemm
elan toolchain install leanprover/lean4:v4.14.0
make build
./golemm check -o pipeline.json examples/pipeline
./golemm verify -cert pipeline.json examples/pipeline
~~~

The [example](examples/pipeline/main.go) launches two workers and collects their results. Try changing a line, even a comment, and rerun `verify`. The certificate now describes a different input.

Install the command on your Go binary path with `go install .`. There are no third-party Go dependencies. The CLI needs the pinned Lean executable on `PATH` for every approval.

## Command line

~~~text
golemm check  [-target os/arch] [-o report.json] DIRECTORY
golemm verify [-target os/arch] -cert report.json DIRECTORY
golemm version
~~~

`check` writes deterministic JSON to stdout or a **new** file. Diagnostics go to stderr. `verify` rebuilds the evidence from the directory, compares it byte for byte, and reruns the proof obligations. Reuse the same target, Go patch version and checker revision for replay. Use a clean checkout when checking a build.

| Exit | Meaning | CI action |
|---|---|---|
| 0 | The requested check or replay succeeded | Continue for this snapshot |
| 1 | Source rejected, with a rule ID and location where available | Block |
| 2 | Inconclusive, including mismatched evidence, missing Lean or invalid invocation | Block |

Automation should require successful completion of the exact `check` or `verify` command. Never treat silence or an old file as approval.

## Scope and guarantees

**Experimental, profile 0.1.** The checker accepts one closed `main` package with no imports. Local mutation, recursion, arrays, structs, maps, slices, channels and direct goroutine launches are supported under the [19 rules](docs/subset.md). This excludes most existing Go applications. The profile intentionally rejects many safe programs.

The [Lean theorem](formal/lean/Golemm/Control.lean) covers data races, memory corruption, nil dereferences, use-after-free, double-free and invalid accesses **in the formal effect model**. The command checks a plan per function and a separate call table in Lean. Correct extraction from Go, runtime contracts, and building the same sources remain trust assumptions. The certificate does not prove equivalence between Go and the model, or certify a binary.

Blocking forever, running out of memory, integer overflow and incorrect results are outside the six properties. See the [verification boundary](docs/verification.md) before relying on a result.

## Reproduce the checks

~~~sh
make lint      # formatting, vet and module integrity
make test      # Go tests with the race detector, including Lean integration
make proof     # clean Lean build, axiom audit and two Z3 queries
make smoke     # build, certify, replay and run the example
~~~

See [CONTRIBUTING](CONTRIBUTING.md) for prerequisites and the merge gate. Please [report incorrect acceptances privately](SECURITY.md).

[Apache License 2.0](LICENSE)
