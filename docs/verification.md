# What an approval means

`golemm check` accepts one target and one snapshot of a package. It produces a JSON certificate only after Lean has checked each function plan and the call table. `golemm verify` requires the source directory as well as the certificate. The certificate is an unsigned replay record. Anyone can generate one. Trust the result of replay, not its origin.

## From files to proof obligations

1. [Package loading](../internal/check/package.go) selects regular files in sorted order, hashes their bytes with SHA-256 and parses those same bytes. The Go type checker resolves declarations and sizes using the selected target. No source imports are allowed.
2. [Expression](../internal/check/expr.go) and [statement](../internal/check/stmt.go) checking traverse the resolved AST, including dead branches. Type and assignment restrictions exclude references in data. Bounds facts use pairs of declaration objects. A [second traversal](../internal/check/coverage.go) checks that statements, calls, indexing, selectors, dereferences and receives were visited. This catches skipped nodes. A visit alone does not establish a correct translation.
3. [Effect extraction](../internal/check/effects.go) emits finite plans using internal constructors, declaration positions, integers and booleans. Struct fields become paths in nested products with a nominal tag. The call table records callee identities, argument roles and goroutine launches.
4. [Replay](../formal/lean/engine.go) uses the embedded theory and regenerates Lean declarations for this input. It runs Lean 4.14.0 with `--trust=0` and warnings as errors in a temporary directory. There is a two-minute deadline for this subprocess stage. Missing output, extra output, an unexpected theorem name or an axiom outside the standard allowlist blocks acceptance.
5. The CLI analyzes the directory again before reporting success. The canonical evidence must still match. For verification, the supplied JSON is compared as bytes. **No Lean text from an external certificate is executed.** Even a change of whitespace in the certificate invalidates the comparison.

The certificate contains the profile, target, Go build version, sorted source names and digests, function signatures and plans, call sites, Lean version and hash of the embedded theory. It contains source identifiers and structural information. Keep it private for private programs.

## What Lean checks

[Replay.lean](../formal/lean/Golemm/Replay.lean) computes which variables are active, which bounds hold and where a protected counter can advance. Its state transitions are checked against the declarative typing rules. A join can drop facts. Each branch must preserve the facts required at the join. Each loop body must restore the loop invariant. An append requires a valid proof for both buffer reuse and growth.

`Golemm.Replay.certified` uses `Golemm.soundness` to turn a successful replay into a proof of `Six` for every execution of the plan. There is no bounded enumeration of inputs or schedules. `Golemm.Replay.linkage` proves that each recorded call matches a declared signature and that launch arguments contain only data or channels. It relies on the recorded roles and resolved callee identities.

| Model property | Predicate in [Safety.lean](../formal/lean/Golemm/Safety.lean) |
|---|---|
| Data race freedom | `RaceFree` confines conflicting ordinary accesses to the same actor. `siblings` excludes conflicts between independent parallel branches. |
| No memory corruption | `NoCorruption` checks permissions and legality of writes. `fieldStore` separately proves preservation of typed product updates. |
| No nil dereference | `NoNil` requires positive identities for touched targets. The main theorem also covers active registers. |
| No use-after-free | `NoUAF` excludes a later access to an identity retired earlier. |
| No double-free | `NoDoubleFree` excludes repeated retirement of the same identity. |
| Valid accesses | `AccessSafe` includes path, type, lifetime and both logical and allocation bounds where applicable. |

## Trust boundary

**The full Go-to-model correspondence remains a manual argument.** Lean rechecks the effects it receives. A bug that omits an effect in both the analyzer and its replay can survive a certificate comparison. Source digests detect changes to the input, not incorrect interpretations of unchanged input.

Each function has a separate proof. Parameters and call results are modeled by local, initialized representatives. Calls are summarized rather than unfolded. For example, the result of a synchronous pointer-returning function may alias an earlier reference in the caller. The local representative does not assert a new physical allocation. The Go argument relies on confinement, non-null origins and preservation of the caller's descriptor, including for recursive calls. The link proof checks roles. It does not reconstruct the entire interprocedural alias graph or simulate the execution of all functions as one program.

The full core includes parallel composition. Generated plans represent launches by argument preparation, handle transfer and the link check. The projection from the actual Go scheduler to the core is not mechanically verified. The Lean lemmas about message contents and publication of immutable strings are checked in the research audit. A complete runtime queue implementation is outside the model.

These assumptions remain essential.

- Trusted components include the file snapshot mechanism, the Go parser and type checker, the extraction and evidence code, the Lean installation and kernel, and the host running them.
- Allocation, garbage collection, synchronization, initialized storage, immutable bytes and typed map operations must honor their contracts. In particular, the collector may retire only live objects without remaining roots. A defective collector that frees a live object is outside the theorem.
- Compilation must use the same files, target and language configuration. Run in an immutable checkout and build with cgo disabled, no overlays, no extra objects, no experiments and no source generation after checking. The CLI does not control a later build. A final re-read does not eliminate concurrent filesystem races.
- Use a trusted toolchain and an isolated, resource-limited runner for untrusted source. A stopped process without a complete success is a failure. Elan may download a missing toolchain, so pre-install it for offline use.

The project has no proof that every Go program admitted by the front end refines its plan. Resolving that gap would require an independently checked translation or a source-level semantics and a simulation theorem. The [research notes](research/README.md) distinguish this obligation from the established model results.
