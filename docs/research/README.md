# Research archive

The project started with a language definition and a mathematical argument in Portuguese. This directory preserves that work alongside the executable proofs. The public project name is **golemm**. The Lean namespace is `Golemm`.

| Question | Start here |
|---|---|
| Which programs are admitted? | [English language reference](../subset.md) and [complete S01–S19 grammar in Portuguese](subset.pt-BR.md) |
| Why should the rules work? | [Mathematical argument and hypotheses](proof.pt-BR.md) |
| What has been mechanized? | [Kernel proof guide](lean.pt-BR.md) and [verification boundary](../verification.md) |
| How does a certificate use the proof? | [Replay checker and its correctness theorem](../../formal/lean/Golemm/Replay.lean) |

## Reproducing the work

Run `make proof` at the repository root with Lean 4.14.0, Python 3, Z3 and a POSIX shell. The script uses a clean temporary directory for each build. [Audit.lean](../../formal/lean/Audit.lean) prints the assumptions of the selected results. Only standard Lean axioms are allowed. The Z3 queries must both print `unsat`.

### Formal development

- [Model](../../formal/lean/Golemm/Model.lean) defines the static and dynamic relations separately. An invalid access can execute in the unchecked machine.
- [Preservation](../../formal/lean/Golemm/Preservation.lean) and [Access](../../formal/lean/Golemm/Access.lean) cover initialization, bounds, permissions and step validity.
- [Trace](../../formal/lean/Golemm/Trace.lean) and [Safety](../../formal/lean/Golemm/Safety.lean) prove properties of arbitrary finite execution prefixes.
- [Regions](../../formal/lean/Golemm/Regions.lean) and [Control](../../formal/lean/Golemm/Control.lean) cover frames, arbitrary interleaving, functions, branches and loops.
- [Data](../../formal/lean/Golemm/Data.lean) and [Values](../../formal/lean/Golemm/Values.lean) cover data transport, field replacement and immutable publication.
- [Examples](../../formal/lean/Golemm/Examples.lean) include a typed concurrent execution, an actual unchecked nil access, its rejection, and a counted loop that replaces its buffer.

The auxiliary [lifetime](../../formal/smt/lifetime.smt2) and [view](../../formal/smt/views.smt2) models use Horn clauses and integer arithmetic. They predate the Lean theorem. An unsatisfiable query only excludes violations in that query's projection.

## References

The source argument uses the [Go specification](https://go.dev/ref/spec) and the [Go memory model](https://go.dev/ref/mem). The reference language is Go 1.26. For the proof chain, read the predicates and hypotheses before interpreting the green CI status.
