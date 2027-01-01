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
golemm check  [-target os/arch] [-boundaries file.json] [-dep-cert file.json ...] [-no-cache] [-j N] [-o report.json] DIRECTORY|./...
golemm verify [-target os/arch] [-boundaries file.json] [-dep-cert file.json ...] [-j N] -cert report.json DIRECTORY
golemm boundaries init [-target os/arch] [-o golemm.boundaries.json] DIRECTORY
golemm cache warm
golemm version
~~~

`check` writes deterministic JSON to stdout (or a JSON array for `./...`) or a **new** file, using a content-addressed `.olean` theory cache and parallel per-function Lean sharding unless `-no-cache` is passed. Diagnostics go to stderr. `verify` rebuilds the evidence from the directory (and any active boundary manifest or verified dependency certificates), compares it byte for byte, and reruns the Lean proof obligations fresh without trusting any local cache. `-dep-cert` (repeatable, plus automatic discovery of sibling `golemm.cert.json` files) lets packages import independently verified Go modules with fail-closed source-hash, profile, toolchain and theory-ID validation. `boundaries init` generates a fail-closed `golemm.boundaries.json` draft (`"review_required": true`) for unaudited external symbols. Reuse the same target, Go patch version, boundary manifest and checker revision for replay. Use a clean checkout when checking a build.

| Exit | Meaning | CI action |
|---|---|---|
| 0 | The requested check or replay succeeded | Continue for this snapshot |
| 1 | Source rejected, with a rule ID and location where available | Block |
| 2 | Inconclusive, including mismatched evidence, missing Lean or invalid invocation | Block |

Automation should require successful completion of the exact `check` or `verify` command. Never treat silence or an old file as approval.

## CI and container usage

Run Golemm in GitHub Actions with the bundled composite action (`.github/actions/golemm`):

~~~yaml
- uses: myrk-kale/golemm/.github/actions/golemm@v0.5.0
  with:
    path: ./...
~~~

Or build and run the self-contained container image with Go 1.26, pinned Lean 4.14.0 and a prewarmed `.olean` theory cache:

~~~sh
docker build -t golemm .
docker run --rm -v "$PWD:/work" -w /work golemm check ./...
~~~

## Scope and guarantees

**Profile 0.5 (`golemm/0.5`).** The checker verifies `main` applications, non-`main` library packages and multi-package `./...` trees together with all transitively imported internal packages of the same Go module, while allowing imports of the Go standard library, independently verified Go modules (via modular certificates), and third-party modules across a verified trust boundary. It ships with an audited stdlib registry (contracts, opaque types, audited opaque fields like `r.Method`/`r.URL.Path`/`r.Body`/`ticker.C`, read-only globals like `sql.ErrNoRows`/`os.Stdout`, and audited opaque constructors like `&http.Server{...}`, `&http.Client{...}`, `&http.Transport{...}`, `&tls.Config{...}`), and supports real Go production patterns:

- **Data-bound mutex (`pkg/gsync`)**: `gsync.Locked[T]` (`NewLocked`, `With`, `WithErr`, `WithResult`, `WithResultErr`) enforces exclusive access to mutable shared state `T` via unique ownership transfer (`ArgMode.move`) at construction and scoped callback access.
- **Linear/affine channel ownership transfer (`S21`)**: channels may carry private handles (`chan []byte`, `chan net.Conn`, `chan Payload`) with compile-time uniqueness and use-after-move rejection across `ch <- h`, `select`, `<-ch`, and `for h := range ch`.
- **Monomorphized generics**: generic structs, functions and methods (`Result[T]`, `WorkerPool[In, Out]`, `slices.*`, `maps.*`, `gsync.*`) instantiated deterministically up to depth 16.
- **Pure and shared closures**: anonymous `func(...) { ... }` literals capturing only effectively-final pure data (`D`) or thread-safe shared (`C`) values, lambda-lifted to verified internal functions and formally proven never to capture private handles (`closureCallback_no_private_capture`).
- **Modular verification certificates**: certificates record `PackagePath`, `Exports`, and `VerifiedDeps`. Downstream packages import verified libraries via `-dep-cert` or automatic discovery of `golemm.cert.json` with fail-closed source-hash, profile, toolchain and theory-ID verification—zero manual boundary boilerplate for verified Go dependencies.
- **Confined and Shared structs, bound callbacks & third-party scaffolding**: goroutine-confined structs (`S_conf`), immutable Shared service structs (`S_shr`), bound method callbacks (`app.handleOrders`), audited `opaque_constructors` in `golemm.boundaries.json` (including callback fields such as `&cobra.Command{RunE: ...}`), and fail-closed `golemm boundaries init`.

The [28 audited Lean theorems](formal/lean/Audit.lean) cover data races, memory corruption, nil dereferences, use-after-free, double-free and invalid accesses **in the formal effect model**, and formally validate the front-end lowering from the serialized Go-subset AST (`Frontend.lean`, `translation_valid`, `func_translation_valid`, `sendMove_consumes_handle`, `methodCallback_no_private_capture`, `closureCallback_no_private_capture`) against the function plans, call table and external boundary calls emitted by the Go analyzer. Linear ownership consumption, fallible-handle activation, `defer` recording, verified callbacks, guarded division and concurrency confinement are checked inside the Lean kernel (`--trust=0 -DwarningAsError=true`). Syntactic serialization, Go compiler/runtime contracts, external dependencies honoring their recorded boundary contracts, and building the exact verified sources remain trust assumptions.

Deadlocks, double-closing a channel, running out of memory, integer overflow and business-logic bugs are outside the six properties. See the [verification boundary](docs/verification.md) before relying on a result.

## Golden production projects

Five production-shaped Go applications (plus a verified shared library) under [examples/golden/](examples/golden/) validate `golemm/0.5` end-to-end with `go test -race ./...`, `golemm check`, and clean `golemm verify`:

- **[examples/golden/rest-api](examples/golden/rest-api)**: Chi router + `database/sql` CRUD + HS256 JWT + `gsync.Locked[MetricsState]` concurrency metrics.
- **[examples/golden/dist-db](examples/golden/dist-db)**: Raft leader election & replication + binary WAL with SHA-256 checksums + atomic gzip snapshots + gRPC/Protobuf framing.
- **[examples/golden/broker](examples/golden/broker)**: Multi-client TCP broker with Pub/Sub + durable WAL queues + linear `chan net.Conn` and `chan []byte` ownership transfer.
- **[examples/golden/reverse-proxy](examples/golden/reverse-proxy)**: HTTPS/TLS + pooled HTTP/2 client + round-robin load balancer + health-check loop + bidirectional RFC 6455 WebSocket relay over `chan net.Conn` and `chan []byte`.
- **[examples/golden/parallel-cli](examples/golden/parallel-cli)** + **[examples/golden/verified-lib](examples/golden/verified-lib)**: Cobra CLI + monomorphized generic `WorkerPool[In, Out]`/`Result[T]`/`FilterOK[T]` + linear `chan FilePayload` + auto-discovered modular certificate for `example.com/verified-lib`.

## Reproduce the checks

~~~sh
make lint      # formatting, vet and module integrity
make test      # Go tests with the race detector, including Lean integration
make proof     # clean Lean build, axiom audit and two Z3 queries
make smoke     # build, certify, replay and run the example
~~~

See [CONTRIBUTING](CONTRIBUTING.md) for prerequisites and the merge gate. Please [report incorrect acceptances privately](SECURITY.md).

[Apache License 2.0](LICENSE)
