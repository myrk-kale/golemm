![golemm — a stone guardian fitting a keystone into a bridge](docs/assets/golemm.png)

[![CI](https://github.com/myrk-kale/golemm/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/myrk-kale/golemm/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/license-Apache_2.0-08605e)](LICENSE)
[![Go 1.26](https://img.shields.io/badge/Go-1.26-007d9c)](go.mod)
[![Lean 4.14.0](https://img.shields.io/badge/Lean-4.14.0-354d61)](formal/lean/lean-toolchain)

**golemm checks a practical, concurrent subset of Go and emits a certificate you can replay with Lean.** It works on ordinary `.go` files—including `main` apps and library packages. Checking a package never runs the program.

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
golemm check  [-target os/arch] [-boundaries file.json] [-no-cache] [-j N] [-o report.json] DIRECTORY|./...
golemm verify [-target os/arch] [-boundaries file.json] [-j N] -cert report.json DIRECTORY
golemm boundaries init [-target os/arch] [-o golemm.boundaries.json] DIRECTORY
golemm cache warm
golemm version
~~~

`check` writes deterministic JSON to stdout (or a JSON array for `./...`) or a **new** file, using a content-addressed `.olean` theory cache and parallel per-function Lean sharding unless `-no-cache` is passed. Diagnostics go to stderr. `verify` rebuilds the evidence from the directory (and any active boundary manifest), compares it byte for byte, and reruns the Lean proof obligations fresh without trusting any local cache. `boundaries init` generates a fail-closed `golemm.boundaries.json` draft (`"review_required": true`) for unaudited external symbols. Reuse the same target, Go patch version, boundary manifest and checker revision for replay. Use a clean checkout when checking a build.

| Exit | Meaning | CI action |
|---|---|---|
| 0 | The requested check or replay succeeded | Continue for this snapshot |
| 1 | Source rejected, with a rule ID and location where available | Block |
| 2 | Inconclusive, including mismatched evidence, missing Lean or invalid invocation | Block |

Automation should require successful completion of the exact `check` or `verify` command. Never treat silence or an old file as approval.

## CI and container usage

Run Golemm in GitHub Actions with the bundled composite action (`.github/actions/golemm`):

~~~yaml
- uses: myrk-kale/golemm/.github/actions/golemm@v0.4.0
  with:
    path: ./...
~~~

Or build and run the self-contained container image with Go 1.26, pinned Lean 4.14.0 and a prewarmed `.olean` theory cache:

~~~sh
docker build -t golemm .
docker run --rm -v "$PWD:/work" -w /work golemm check ./...
~~~

## Scope and guarantees

**Profile 0.4 (`golemm/0.4`).** The checker verifies `main` applications, non-`main` library packages and multi-package `./...` trees together with all transitively imported internal packages of the same Go module, while allowing imports of the Go standard library and third-party modules across a verified trust boundary. It ships with an audited stdlib registry (~180 contracts, opaque types, audited opaque fields like `r.Method`/`r.URL.Path`/`r.Body`/`ticker.C`, read-only globals like `sql.ErrNoRows`/`os.Stdout`, and audited opaque constructors like `&http.Server{...}`/`&http.Client{...}`), and supports real Go production patterns:

- **Confined and Shared structs**: structs containing slices/maps/pointers/confined opaques (goroutine-confined, all handle fields required at construction to preserve `NoNil`) and immutable Shared service structs (`*sql.DB`, `*slog.Logger`, `*atomic.Int64`, `*sync.WaitGroup`, `chan struct{}`) safe to share across goroutines.
- **Bound method callbacks**: `mux.HandleFunc("GET /orders", app.handleOrders)` on value or Shared receivers (never capturing private/Confined handles).
- **Production idioms**: `context.CancelFunc`, `new(sync.WaitGroup)`, `new(atomic.Int64)`, `chan struct{}`, guarded variable division (`d != 0`), `len(s) > 0` (`s[0]`), `i >= 0 && len(s) > i`, slice/map composite literals, nested single-return calls, multi-return call forwarding (`return f(...)`), methods, `defer`, `switch`, `select`, `for range`, directional channels, floats, shifts, `byte`/`rune`, `iota`, struct tags and `copy`/`delete`/`close`/`clear`.
- **Fail-closed third-party scaffolding**: `golemm boundaries init` discovers unaudited external calls and writes a draft manifest with `"review_required": true` that `golemm check` rejects until reviewed.

The [24 audited Lean theorems](formal/lean/Golemm/Frontend.lean) cover data races, memory corruption, nil dereferences, use-after-free, double-free and invalid accesses **in the formal effect model**, and formally validate the front-end lowering from the serialized Go-subset AST (`Frontend.lean`, `translation_valid`, `func_translation_valid`, `methodCallback_no_private_capture`) against the function plans, call table and external boundary calls emitted by the Go analyzer. Fallible-handle activation, `defer` recording, verified callbacks, guarded division and concurrency confinement are checked inside the Lean kernel (`--trust=0 -DwarningAsError=true`). Syntactic serialization, Go compiler/runtime contracts, external dependencies honoring their recorded boundary contracts, and building the exact verified sources remain trust assumptions.

Deadlocks, double-closing a channel, running out of memory, integer overflow and business-logic bugs are outside the six properties. See the [verification boundary](docs/verification.md) before relying on a result.

## Reproduce the checks

~~~sh
make lint      # formatting, vet and module integrity
make test      # Go tests with the race detector, including Lean integration
make proof     # clean Lean build, axiom audit and two Z3 queries
make smoke     # build, certify, replay and run the example
~~~

See [CONTRIBUTING](CONTRIBUTING.md) for prerequisites and the merge gate. Please [report incorrect acceptances privately](SECURITY.md).

[Apache License 2.0](LICENSE)
