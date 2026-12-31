# Contributing to golemm

Use Go 1.26.x, Elan with Lean 4.14.0, Python 3, Z3, GNU Make and a C compiler for the Go race detector. No Go or Lean package downloads are needed after the toolchains are installed.

~~~sh
elan toolchain install leanprover/lean4:v4.14.0
go test -short ./...
make
~~~

`-short` skips the integration checks that execute Lean. Run the full suite before opening a PR. To exercise the parser and policy boundary, use `go test ./internal/check -run '^$' -fuzz '^FuzzSource$' -fuzztime 30s -parallel 2`.

## Changes to the language

1. Identify the relevant [rule](docs/subset.md) and give the smallest Go program that motivates the change.
2. Add an accepted case, a rejected case and a regression test for any fact invalidated by the operation. Include an uncalled function or a nested expression if coverage could be lost.
3. Update the extraction, the Lean model and replay proof when the effect changes. Preserve rejection of unsupported forms. Include a negative replay check for a new proof rule.
4. Update both language references and the [trust boundary](docs/verification.md). Explain whether the certificate profile or format must change. Never bypass a failing proof or relax the axiom audit to make a test pass.

For documentation-only changes, check relative links and keep examples valid Go. For code, use gofmt. Source submitted to golemm follows the restricted grammar. The implementation itself uses ordinary Go.

## Pull requests

Open a focused PR against `main`. CI runs Go formatting, vet, tests with the race detector, short fuzzing, cross-builds, proof checks and a certificate round trip. The `golemm-merge` status depends on both jobs. A skipped or cancelled job cannot satisfy the gate. Update the branch against main and resolve review conversations before squash merge.

Report false acceptances through [private vulnerability reporting](SECURITY.md). Contributions are under the [Apache License 2.0](LICENSE).
