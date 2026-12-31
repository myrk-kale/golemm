# golemm 0.2 language reference

[Project](../README.md) · [Full normative grammar in Portuguese](research/subset.pt-BR.md) · [Verification](verification.md)

The accepted language is the intersection of valid Go 1.26 and the rules below. Everything outside the productions is rejected, even in unreachable code. No comments, flags or source annotations waive a rule.

## Source unit

**S01 · Target.** Check a finite snapshot for one of `linux/amd64`, `linux/arm64` or `darwin/arm64`. Each uses 64-bit int, standard gc sizes, ordinary Go semantics, no cgo, overlays, experimental modes or code injection. Changing the toolchain, target or source requires rechecking.

**S02 · Application module and imports.** Check the target `main` package together with every transitively imported internal package belonging to the same Go module. Every internal package directory must contain regular source files matching `^[A-Za-z][A-Za-z0-9]*[.]go$`, with no `init` functions, mutable package variables, tests, platform suffixes, build tags, assembly, foreign objects, symlinks or compiler directives. The entry package must declare `package main` and exactly one `func main()`. Explicit imports of the Go standard library and third-party modules are permitted, except `"unsafe"`, `"C"`, `"runtime/cgo"`, blank (`_`) imports and dot (`.`) imports. Ordinary comments start with `// ` or are empty `//` lines; no continued comments or block comments. Metadata and documentation in the directory are outside the program.

**S03 · Resolution.** Require complete parsing, name resolution and Go type checking for the entire package. Every function needs a body. Parentheses for grouping are transparent. An explicit empty statement is not in the grammar.

**S04 · Names.** Declared names match `^[A-Za-z][A-Za-z0-9_]*$`. No blank identifiers, shadowing or redefining predeclared names. Facts follow declaration identity, including across files and sibling scopes.

## Types and declarations

~~~text
I = int | int8 | int16 | int32 | int64 | uint | uint8 | uint16 | uint32 | uint64
B = I | bool | string
D = B | [N]D | S
H = *D | []D | map[B]D
C = chan D
T = D | H | C
~~~

**S05 · Layout.** N is a positive decimal integer literal at most 2147483647. S names a nonempty package-level struct with one explicit field per declaration, each of type D. Field dependencies must be acyclic, layouts representable. No tags, embedding, aliases, other named types, type parameters, interfaces, function types, floats, uintptr or variadics. Spell byte as uint8 and rune as int32.

**S06 · Transport.** A D value can contain only data, recursively. Copying a string may share immutable bytes. H may alias within one goroutine. Only C may cross a goroutine boundary as a handle. Channel elements are D. Putting a slice inside a struct cannot make the slice transferable.

**S07 · Declarations.** At package scope use individual struct declarations, `const x B = e` with a Go constant expression, or named functions. Each parameter has one name and type T. A function has zero results or one unnamed result of type T. Synchronous calls and returns may carry H. Direct and mutual recursion are permitted. No methods or iota.

**S08 · Assignment.** Types must match, subject to ordinary Go representability of untyped constants. Short declarations use default types. No explicit conversions or interface coercion.

## Expressions

Here x, p, a, i, m, s and c denote simple variables. The grammar uses Go precedence. The ellipsis in this document denotes repetition, never Go variadic expansion.

~~~text
e = literal | true | false | constant | x | (e)
  | unary e | e binary e | len(x) | e.f | *p
  | a[j] | m[e] | S{f: e, ...}
j = constant integer expression | i of type int
L = x | *p | a[j] | L.f
r = e | new(D) | make([]D,n) | make(map[B]D)
  | make(chan D) | make(chan D,n) | append(s,e)
  | f(e,...) | <-c
~~~

**S09 · Pure expressions.** Decimal integer literals have no separators or leading zero except 0. Raw and interpreted Go strings are allowed. Unary operators are `! + - ^`. Binary operators are `+ - * / % & | ^ &^ == != < <= > >= && ||` on data only. Division and remainder need a nonzero constant divisor. Use len on an array, slice, string or map variable. Struct literals must name and initialize every field once. No other composite literals.

**S10 · Reads.** Field names select direct struct fields. Write `(*p).f` for a pointer. Index only array, slice or string variables under S15. String indexes read uint8. A missing map entry yields the zero of D. No slicing, address-taking, two-result lookups or implicit pointer dereference.

**S11 · Writes.** L must be writable. String bytes are immutable. Replace an H or C descriptor only as a whole variable. A map update has its own production below.

**S12 · Effects.** The extra forms of r occur only as complete initializers or variable assignment right sides. n is a decimal literal from 0 through 2147483647. An initial slice has equal length and capacity. Append one data element. Call a declared function with pure arguments. Receive one data element. Use `new(D)` with a type only.

## Statements

~~~text
block = { statement ... }
statement = block | var x D | var x T = r | x := r
          | x = r | L = e | m[e] = e | x++ | x--
          | f(e,...) | go f(e,...) | c <- e
          | if e block [else block]
          | for block | for e block
          | for i := 0; i < len(a); i++ block
          | return | return e
~~~

**S13 · Initialization.** Short declarations always introduce a new variable. Only D may use implicit zero initialization. Every H or C comes from a valid constructor, copy, argument or result. No nil. Only integer variables may be incremented or decremented. Calls used as statements have no results. No multiple assignments, compound assignments, closures, defer, select, range, labels, break, continue or goto.

**S14 · Concurrency.** Launch only a named function with no result and parameters of type D or C. The caller evaluates all arguments before launch. Passing `*p` copies the pointed-to data. Passing p itself is rejected. Channels send and receive data only. No close, capturing closures, channel-of-channel or private reference sharing.

## Bounds and verdict

**S15 · Index proof.** A fact (i,a) means `0 <= i && i < len(a)` at that point. Functions start with no facts. A constant index is accepted only for arrays within their static length. An int variable requires the exact current pair. These rules apply inside destinations, keys, calls, returns and launch arguments. Maps use key types instead.

**S16 · Branches.** Validate the entire condition using existing facts. Only the exact guard above adds a fact to the true block. The false branch starts with the incoming facts. Discard facts at the join, even without else. No inference between the operands of a condition.

**S17 · Loops.** Drop incoming bounds before loop entry. A condition in the recognized form can establish a fact each iteration. A counted loop must have exactly the form in the grammar and introduce a fresh counter. The body may never assign to the counter. Testing against the current length proves that the post-increment fits in int even when the body replaces the sequence. Drop facts after the loop.

**S18 · Invalidation.** Check operands and destinations before changing variables. Rebinding an index or a base kills every fact mentioning it, including on receive, increment, append or function return. Writing an element, field, pointed-to value or map entry preserves facts. Scope exit removes local names. After a return, check any remaining text without bounds facts.

**S19 · Positive evidence and formal front-end validation.** Accept only a complete derivation for the exact current module snapshot and boundary manifest. Independently of `internal/check`, a purely syntactic serializer exports the Go-subset AST to Lean, where `Golemm.Frontend.translation_valid` proves that the AST passes front-end checking and lowers to the exact function plans, call table and external boundary calls emitted by the Go analyzer. A known violation is a rejection. Missing proof evidence, unsupported targets, checker or front-end mismatches, conflicting snapshots, timeout and replay failures block approval. The consumer must check the exit status.

## Trust boundaries

**S20 · External call contracts.** External packages (Go standard library and third-party modules) are trusted dependencies whose implementations are not analyzed by golemm. Cross-package reads or writes of external package variables are rejected. External constants of base types (`B`) are allowed. Every call to an external package function must satisfy a boundary contract:

- **Implicit pure-data contract.** A synchronous call to an external function whose signature uses only pure data types (`D`, including variadic `...D` or `...any` when every supplied argument has type `D`) and returns nothing or a single `D` value is automatically admitted without a manifest entry.
- **Explicit manifest contracts (`golemm.boundaries.json` or `-boundaries`).** Calls passing mutable handles (`H`), channels (`C`), receiving a handle or channel result (`fresh_handle`, `fresh_channel`), or launched via `go` require an explicit contract entry for `package` and `symbol`.
- **Borrowing mutable handles (`borrow`).** Passing a pointer, slice or map across the boundary requires an explicit `borrow` parameter mode, guaranteeing that the external function neither retains the handle after returning nor shares it with another goroutine. Distinct mutable handles must not be passed in ways that break confinement, and `any` parameters still reject handles unless explicitly contracted.
- **Spawning external calls (`allow_spawn`).** Launching an external function with `go` requires `allow_spawn: true` in its contract and still forbids private handles (`H`) in arguments—only pure data (`D`) and channels (`C`) may cross a goroutine launch boundary, matching S14.
- **Certificate recording.** Every trusted external package (with module path and version when resolved from a module), every active boundary contract, its manifest SHA-256 and every external call site are recorded deterministically in the JSON certificate.

## Common boundary cases

| Code in a well-typed context | Outcome |
|---|---|
| `go consume(*p)` with an int parameter | Accepted |
| `go mutate(p)` with a pointer parameter | S14 |
| `a[0]` for a nonempty array | Accepted |
| `s[0]` for a slice just created with length 1 | S15 |
| `s[i]` after `s = append(s, v)` inside a guard | S15 after S18 kills the pair |
| `var p *int` immediately followed by an assignment | Rejected at the declaration |
| `if i >= 0 && i < len(s)` followed by indexing | S15 because S16 recognizes only the canonical spelling |
| `strings.ToUpper(s)` or `fmt.Println(x)` with `x` of type `D` | Accepted (implicit pure-data S20 contract) |
| `external.Process(buf)` on `[]uint8` without `golemm.boundaries.json` | S20 |
| `external.Process(buf)` with explicit `borrow` contract | Accepted and recorded in certificate |
| `go external.Process(buf)` even with `allow_spawn: true` | S20 (private handle cannot cross `go`) |
| `import "unsafe"` or reading `os.Args` | S02 / S20 |

The [regression cases](../internal/check/check_test.go) and [running example](../examples/pipeline/main.go) are useful when changing a rule.
