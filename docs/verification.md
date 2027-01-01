# What an approval means

`golemm check` accepts one target, one snapshot of an application module (entry `main` or library package plus all transitively imported internal packages) and an optional boundary manifest (`golemm.boundaries.json` or `-boundaries`). It produces a JSON certificate only after Lean has validated the front-end AST lowering, every function plan, the internal call table and every external boundary call. `golemm verify` requires the source directory (and active boundary manifest) as well as the certificate. The certificate is an unsigned replay record. Anyone can generate one. Trust the result of replay, not its origin.

## From files to proof obligations

1. [Module loading](../internal/loader/loader.go) discovers the target package and every transitively imported internal package of the same Go module, selects regular non-test files in sorted order, hashes their bytes with SHA-256 and parses those same bytes. External dependencies (Go standard library and third-party modules) are resolved via Go export data (`CGO_ENABLED=0`) for type checking without analyzing their source code. `"unsafe"`, `"C"`, `"runtime/cgo"`, blank and dot imports are rejected (`S02`). The built-in audited stdlib registry ([stdlib.go](../internal/loader/stdlib.go)) is merged with any user `golemm.boundaries.json` / `-boundaries` manifest (fail-closed on invalid entries or overrides) and hashed.
2. [Expression](../internal/check/expr.go), [statement](../internal/check/stmt.go) and [boundary](../internal/check/boundary.go) checking traverse the resolved AST of every internal package, including dead branches. Type and assignment restrictions exclude references in data. External calls are checked against built-in stdlib contracts, implicit pure-data contracts or explicit manifest contracts (`S20`). Bounds facts, error non-nil guards and pending fallible handles use declaration identities. A [second traversal](../internal/check/coverage.go) checks that statements, calls, indexing, selectors, dereferences and receives were visited.
3. [Effect extraction](../internal/check/effects.go) emits finite plans using internal constructors, declaration positions, integers and booleans. Struct fields become paths in nested products with a nominal tag. The call table records internal callee identities (including methods and callbacks), argument roles and goroutine launches; the external call table records every boundary contract invocation, its return roles and its callback targets.
4. [Independent front-end serialization](../internal/frontend/frontend.go) has zero imports from `internal/check`. It walks the raw loaded AST and emits a purely syntactic `Golemm.Frontend.SProg` Lean term plus its SHA-256 digest (`FrontendSHA256`), without running flow analysis, bounds tracking, fallible-handle activation or effect lowering.
5. [Replay](../formal/lean/engine.go) embeds the formal theory—including [Frontend.lean](../formal/lean/Golemm/Frontend.lean)—compiles it into a `TheoryID`-keyed `.olean` unit with `--trust=0 -DwarningAsError=true`, and checks each function in parallel shards via `Golemm.Frontend.func_translation_valid` (proving `f_k.sig = expectedSig_k` so the verified function list matches the global signature table bijectively). For `golemm check`, both the `.olean` theory and content-addressed per-function proof markers may be cached locally (bypassed via `-no-cache`). For `golemm verify`, local caches are **never** used: the theory `.olean` is compiled fresh into an isolated temporary directory and every function is replayed from scratch in Lean 4.14.0 (`--trust=0 -DwarningAsError=true`). Missing output, extra output, an unexpected theorem name or an axiom outside the standard allowlist blocks acceptance.
6. The CLI reloads and re-analyzes the directory before reporting success. The canonical evidence and front-end AST digest must still match. For verification, the supplied JSON is compared as bytes. **No Lean text from an external certificate is executed.** Even a change of whitespace in the certificate invalidates the comparison.

The certificate contains the profile (`golemm/0.5`), target, Go build version, `PackagePath`, exported function summaries (`Exports`), verified dependency digests (`VerifiedDeps`), sorted source names and digests, trusted external dependencies, active opaque external types, active boundary contracts (tagged with source `stdlib`, `verified_cert`, `inferred` or `manifest`), manifest digest, function signatures and plans, internal call sites, external boundary call sites, front-end AST digest, Lean version and hash of the embedded theory. It contains source identifiers and structural information. Keep it private for private programs.

## What Lean checks

[Frontend.lean](../formal/lean/Golemm/Frontend.lean) defines a formal Go-subset AST (`SProg`), its canonical front-end checker (`checkProg`) and its canonical lowerers (`lowerFunc`, `lowerCalls`, `lowerExtCalls`). All 28 audited theorems in [Audit.lean](../formal/lean/Audit.lean) are verified with `--trust=0 -DwarningAsError=true` and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

`Golemm.Frontend.func_translation_valid` and `Golemm.Frontend.translation_valid` prove that:

- the serialized AST satisfies all structural, bounds-tracking, non-empty `len(a) > 0`, non-zero divisor `d != 0`, error-guard, fallible-handle, linear ownership/move uniqueness (`S21`), invalidation, concurrency and external boundary checks (`checkFunc` / `checkProg`);
- linear channel moves (`.move` / `.recvMove`) and `ArgMode.move` boundary transfers (`.transferOut`, e.g. `gsync.NewLocked`) retire the moved handle in the sender and reject aliased moves or use-after-move (`sendMove_consumes_handle`, `noUseAfterMove`, `noMoveAfterAlias`);
- fallible-handle activation is derived **inside Lean** from each boundary's declared `retModes` (`boundaryFallible`), never trusted from the Go analyzer—a handle returned alongside an error cannot be used until `err == nil` is proven, and fallible calls cannot be nested inside expressions;
- the plans, internal call sites and external boundary calls emitted by the Go analyzer match the canonical Lean lowering identically (closing the gap where a bug in `internal/check` could silently omit `go`, drop a dereference, ignore a slice rebinding, skip a `defer` or skip an external call);
- every `go` launch—internal or external—is recorded and carries no private handle (`goCall_no_private_escape`, `goExtCall_no_private_escape`), including under `ArgMode.read`;
- every `defer` call—internal or external—is recorded in the call/boundary tables (`deferCall_recorded`, `deferExtCall_recorded`);
- every callback passed across an external boundary—top-level function, bound method (`app.handleOrders`) or lambda-lifted pure/shared closure (`st.With(func(s *S) { ... })`)—names a verified internal function (`callbacks_verified`) and never captures a private/Confined handle (`methodCallback_no_private_capture`, `closureCallback_no_private_capture`);
- every lowered function plan satisfies `Six` and every internal call satisfies `LinkSafe`.

[Replay.lean](../formal/lean/Golemm/Replay.lean) computes which variables are active, which bounds hold and where a protected counter can advance. Its state transitions are checked against the declarative typing rules. A join can drop facts. Each branch must preserve the facts required at the join. Each loop body must restore the loop invariant. An append requires a valid proof for both buffer reuse and growth.

`Golemm.Replay.certified` uses `Golemm.soundness` to turn a successful replay into a proof of `Six` for every execution of the plan. There is no bounded enumeration of inputs or schedules. `Golemm.Replay.linkage` proves that each recorded internal call matches a declared signature and that launch arguments contain only data, channels or shared thread-safe handles. `Golemm.Frontend.boundariesVerified` proves that every external call satisfies its active boundary contract (`BoundarySafe`).

| Model property | Predicate in [Safety.lean](../formal/lean/Golemm/Safety.lean) |
|---|---|
| Data race freedom | `RaceFree` confines conflicting ordinary accesses to the same actor. `siblings` excludes conflicts between independent parallel branches. |
| No memory corruption | `NoCorruption` checks permissions and legality of writes. `fieldStore` separately proves preservation of typed product updates. |
| No nil dereference | `NoNil` requires positive identities for touched targets. The main theorem also covers active registers and fallible handles. |
| No use-after-free | `NoUAF` excludes a later access to an identity retired earlier. |
| No double-free | `NoDoubleFree` excludes repeated retirement of the same identity. |
| Valid accesses | `AccessSafe` includes path, type, lifetime and both logical and allocation bounds where applicable. |

## Trust boundary

**Conditional guarantee:** Every verified internal package satisfies the six safety properties in the formal model, **provided that** the Go compiler, runtime, syntactic AST serializer and trusted external dependencies honor their contracts.

**Outside the six properties (not proven):** Deadlocks, goroutine leaks, closing a channel twice or sending on a closed channel, out-of-memory conditions, integer overflow, float NaN/Inf arithmetic, panics inside external libraries and business-logic correctness are outside the six formal properties.

**What changed with formal front-end validation:** `internal/check`'s bounds tracking, fallible-handle tracking, invalidation and effect-plan lowering are no longer trusted—Lean independently validates and lowers the serialized Go-subset AST (`Frontend.lean`) and checks exact equality against the evidence emitted by `internal/check`. The remaining translation trust base is narrowed to the thin, purely syntactic transliterator in [internal/frontend](../internal/frontend/frontend.go) (plus `go/parser` and `go/types`) and the correspondence between the formal Go-subset AST semantics and real Go runtime execution.

Each function has a separate proof. Parameters and call results are modeled by local, initialized representatives. Calls are summarized rather than unfolded. The link proof checks roles and callback membership rather than reconstructing the entire interprocedural alias graph or simulating the Go scheduler.

These assumptions remain essential:

- Trusted components include the file snapshot mechanism, `go list` / Go export data loading, the Go parser and type checker, the syntactic AST serializer (`internal/frontend`), the Lean installation and kernel, and the host running them.
- External dependencies (Go standard library and third-party modules) are trusted to honor the opaque type classifications and boundary contracts recorded in the certificate: `data` calls do not mutate caller handles, `read` and `borrow` calls do not retain or asynchronously share handles after returning, `shared` handles are thread-safe, `fresh_*` calls return initialized handles, and `fallible_*` calls return an initialized handle whenever `err == nil`.
- Allocation, garbage collection, synchronization, initialized storage, immutable bytes and typed map operations must honor their contracts.
- Compilation must use the same files, target, boundary manifest and language configuration. Run in an immutable checkout and build with cgo disabled, no overlays, no extra objects, no experiments and no source generation after checking.
- Use a trusted toolchain and an isolated, resource-limited runner for untrusted source. A stopped process without a complete success is a failure. Elan may download a missing toolchain, so pre-install it for offline use.

The project proves that the serialized Go-subset AST lowers faithfully to the checked effect plans and boundary calls (`translation_valid`), while full semantic equivalence between the Go language specification / runtime and the formal model remains outside the mechanized proof. The [research notes](research/README.md) distinguish this obligation from the established model results.
