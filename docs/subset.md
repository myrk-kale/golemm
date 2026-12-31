# golemm 0.3 language reference

[Project](../README.md) · [Full normative grammar in Portuguese](research/subset.pt-BR.md) · [Verification](verification.md)

The accepted language is the intersection of valid Go 1.26 and the rules below. Everything outside the productions is rejected, even in unreachable code. No comments, flags or source annotations waive a rule.

## Source unit

**S01 · Target.** Check a finite snapshot for one of `linux/amd64`, `linux/arm64` or `darwin/arm64`. Each uses 64-bit int, standard gc sizes, ordinary Go semantics, no cgo, overlays, experimental modes or code injection. Changing the toolchain, target or source requires rechecking.

**S02 · Application module and imports.** Check the target package (either `package main` with one `func main()` or a non-`main` library package) together with every transitively imported internal package belonging to the same Go module. Every internal package directory must contain regular source files matching `^[A-Za-z][A-Za-z0-9_]*[.]go$`, without platform suffixes (`_linux.go`, `_arm64.go`, etc.), `init` functions, mutable package variables, build tags, assembly, foreign objects, symlinks or compiler directives. `*_test.go` files in the directory are skipped during production verification. Explicit imports of the Go standard library and third-party modules are permitted, except `"unsafe"`, `"C"`, `"runtime/cgo"`, blank (`_`) imports and dot (`.`) imports. Ordinary comments start with `// ` or are empty `//` lines; no continued comments or block comments.

**S03 · Resolution.** Require complete parsing, name resolution and Go type checking for the entire package. Every function and method needs a body. Parentheses for grouping are transparent. An explicit empty statement is not in the grammar.

**S04 · Names.** Declared names match `^[A-Za-z][A-Za-z0-9_]*$`. No shadowing or redefining predeclared names. The blank identifier `_` is allowed only as a discarded target in multi-value assignments (`_, err := ...`) and `for range` loops (`for _, v := range ...`). Facts follow declaration identity, including across files and sibling scopes.

## Types and declarations

~~~text
I = int | int8 | int16 | int32 | int64 | uint | uint8 | uint16 | uint32 | uint64
    | byte | rune
F = float32 | float64
B = I | F | bool | string | DefinedBasic
O_val = opaque external value type (e.g. time.Time, time.Duration, io/fs.FileMode)
D = B | error | O_val | [N]D | S
O_conf = opaque external confined handle (e.g. *os.File, http.ResponseWriter, *http.Request, *bytes.Buffer, *sql.Rows)
H = *D | []D | map[K]D | O_conf
O_shr = opaque external thread-safe handle (e.g. context.Context, *http.ServeMux, *sql.DB, *slog.Logger, *regexp.Regexp)
C = chan D | <-chan D | chan<- D | O_shr
T = D | H | C
~~~

**S05 · Layout.** `N` is a positive constant integer at most `2147483647`. `S` names a nonempty package-level struct with one or more explicit fields of type `D` (struct tags such as `` `json:"name"` `` are preserved). `DefinedBasic` is a package-level named basic type (e.g. `type OrderID int64`). `K` is any comparable scalar key type (`I`, `F`, `bool`, `string`, `DefinedBasic`, or `O_val`). `byte` (`uint8`) and `rune` (`int32`) are accepted. No type aliases (`type X = Y`), struct embedding, type parameters (generics), arbitrary interfaces, function types, complex numbers, `uintptr` or variadic user functions.

**S06 · Transport.** A `D` value can contain only pure data, recursively (`error` and `O_val` are immutable value types). Copying a string may share immutable bytes. `H` (including confined opaque handles `O_conf`) may alias within one goroutine only. Only `C` (directional or bidirectional channels of `D`, and thread-safe shared opaque handles `O_shr`) may cross a goroutine boundary as a handle. Channel elements are `D`.

**S07 · Declarations.** At package scope use struct declarations, named basic types, single or grouped `const (...)` declarations (including `iota`), named functions, and methods on internal named types (`func (r S) M(...)` or `func (r *S) M(...)`). Multi-name parameter lists (`a, b int`) and multiple unnamed results (`(D, error)`) are supported. Synchronous calls and returns may carry `H` or `C`. Direct and mutual recursion are permitted. No `init` functions or named results.

**S08 · Assignment.** Types must match, subject to ordinary Go representability of untyped constants. Explicit scalar conversions (`float64(n)`, `uint(len(s))`, `OrderID(42)`) and `[]byte(s)` / `string(b)` conversions are supported.

## Expressions

Here `x`, `p`, `a`, `i`, `m`, `s` and `c` denote simple variables.

~~~text
e = literal | true | false | nil (error only) | constant | x | (e)
  | unary e | e binary e | T(e) | err.Error() (guarded)
  | len(x) | cap(x) | min(e,...) | max(e,...)
  | e.f | p.f | *p | a[j] | m[e] | S{f: e, ...}
j = constant integer expression | i of type int
L = x | *p | p.f | a[j] | L.f
r = e | new(D) | make([]D, len [, cap]) | make(map[K]D [, hint])
  | make(chan D [, cap]) | []byte(e) | string(b)
  | append(s, e, ...) | copy(dst, src)
  | f(e,...) | recv.M(e,...) | <-c
~~~

**S09 · Pure expressions.** Decimal, hex (`0x`), octal (`0o`), binary (`0b`), underscore-separated integers, floating-point, rune (`'A'`), raw and interpreted strings are allowed. `nil` is allowed **only** where an `error` value is expected (`return zero, nil`, `err != nil`, `err == nil`, struct `error` field, `error` parameter). Calling `err.Error()` requires a proven non-nil guard (`err != nil` on that error variable in the current branch). Unary operators are `! + - ^`. Binary operators are `+ - * / % << >> & | ^ &^ == != < <= > >= && ||` on data only. Integer `/` and `%` require a nonzero integer constant divisor; float `/` is allowed on `float32`/`float64`; shifts `<<` and `>>` require an unsigned RHS or a non-negative integer constant. `len` accepts array, slice, string or map variables; `cap` accepts array, slice or channel variables; `min` and `max` accept pure data. Keyed struct literals may omit fields (zero-initialized).

**S10 · Reads.** Field names select direct struct fields, including `p.f` on a `*S` variable (implicit dereference lowered to `.deref`). Opaque external types cannot be dereferenced or have fields accessed directly. Index only array, slice or string variables under S15. String indexes read `uint8`. Single-result `m[k]` yields the zero value of `D` when absent; two-result `v, ok := m[k]` is supported on assignments. No slice reslicing (`s[a:b]`) or address-taking (`&x`).

**S11 · Writes.** `L` must be writable. String bytes are immutable. Replace an `H` or `C` descriptor only as a whole variable. Map entries are written via `m[k] = e`, `m[k] op= e`, `m[k]++`/`--`, `delete(m, k)` or `clear(m)`.

**S12 · Effects.** Constructor and effect forms of `r` occur only as complete initializers or assignment right sides. `make([]D, len [, cap])` accepts non-negative integer constants (`cap >= len`, up to `2147483647`) or a single dynamic unsigned length `make([]D, u)`. `make(map[K]D, hint)` and `make(chan D, cap)` accept a non-negative constant or unsigned integer. `append` accepts one or more data elements. `copy(dst, src)` copies between slices (or string into `[]byte`). Internal method calls must match the declared receiver type without implicit addressing (`p.M()` for `*S`, `v.M()` for `S`).

## Statements

~~~text
block     = { statement ... }
statement = block | var x D | var x [T] = r | x := r | x = r
          | x1, x2, ... := r | x1, x2, ... = r
          | L = e | L op= e | L++ | L-- | m[e] = e
          | delete(m, e) | close(c) | clear(x) | copy(dst, src)
          | f(e,...) | go f(e,...) | defer f(e,...) | c <- e
          | if [init;] e block [else (if ... | block)]
          | switch [init;] [e] { case e,...: ... default: ... }
          | select { case comm: ... default: ... }
          | for block | for e block | for init; [e]; [post] block
          | for i := 0; i < len(a); i++ block
          | for [k [, v]] := range src block
          | break | continue | return [e, ...]
~~~

**S13 · Initialization and control.** Short declarations introduce new variables (or redeclare at least one new variable in multi-assign). Only `D` may use implicit zero initialization. Every `H` or `C` comes from a valid constructor, copy, argument or validated call result. Compound assignments (`+=`, `-=`, `*=`, `&=`, `|=`, `^=`, `&^=`, `<<=`, `>>=`, `/=`, `%=`) and `++`/`--` work on variables, struct fields, dereferenced pointers, array/slice elements and map entries. `defer` is allowed at function scope and rejected inside loops. Unlabeled `break` and `continue` are allowed inside loops (including inside `select` within a loop). Multi-value assignments support calls, `v, ok := m[k]`, and `v, ok := <-ch`, with `_` to discard unwanted results. No closures, labeled breaks, `fallthrough`, `goto`, `panic` or `recover`.

**S14 · Concurrency.** Launch only a named function (no results) with parameters of type `D` or `C` (channels and thread-safe shared opaque handles `O_shr`). Private handles (`*D`, `[]D`, `map[K]D`, confined opaque handles `O_conf`) can never cross `go`. Directional channels (`<-chan D`, `chan<- D`), `close(ch)`, `for v := range ch`, `v, ok := <-ch` and non-empty `select` (with channel send/receive/default) are supported.

## Bounds, fallible handles and verdict

**S15 · Index proof.** A fact `(i, a)` means `0 <= i && i < len(a)` at that point. Constant indices are accepted only for arrays within their static length. An `int` variable requires the exact current pair.

**S16 · Branches, switch and select.** `if [init;] cond` supports `else if` chains and recognizes:
- Bounds guard `0 <= i && i < len(a)` (adds fact in the true branch).
- Error guards `err != nil` and `err == nil`: prove `err` non-nil for `err.Error()` in the `!= nil` branch, and activate pending **fallible handles** (e.g. `f` from `f, err := os.Open(...)`) on the `err == nil` path—including straight-line continuation after `if err != nil { return ... }`.

`switch` (with optional init and tag) and non-empty `select` discard bounds facts at the join.

**S17 · Loops.** Incoming bounds are dropped before loop entry. Supported loop forms:
- Counted `for i := 0; i < len(a); i++` (establishes `(i, a)` and locks counter `i`).
- Condition `for cond` (recognizes `0 <= i && i < len(a)`).
- General 3-clause `for init; cond; post` and infinite `for {}`.
- `for range` over slices, arrays, strings, maps, channels (`for v := range ch`) and integers (`for i := range n`).

**S18 · Invalidation.** Check operands and destinations before changing variables. Rebinding an index or base kills every bounds fact mentioning it; rebinding an error or pending handle clears the associated guard/pending entry.

**S19 · Positive evidence and formal front-end validation.** Accept only a complete derivation for the exact module snapshot and boundary manifest. Independently of `internal/check`, [internal/frontend](../internal/frontend/frontend.go) exports the raw Go-subset AST to Lean, where `Golemm.Frontend.translation_valid` proves that the AST passes front-end checking (including fallible-handle activation derived directly from boundary declarations, defer/callback checks, and concurrency confinement) and lowers identically to the function plans, call table and external calls emitted by the Go analyzer.

## Trust boundaries

**S20 · External call contracts and stdlib registry.** External packages (Go standard library and third-party modules) are trusted dependencies whose implementations are not analyzed by golemm. Cross-package reads or writes of external package variables are rejected. External base/value constants (e.g. `http.StatusOK`, `time.Second`, `math.MaxInt32`) are allowed. Every external call must satisfy a boundary contract from one of three sources:

1. **Built-in audited stdlib registry** ([internal/loader/stdlib.go](../internal/loader/stdlib.go)): ships pre-audited opaque types (`value`, `confined`, `shared`) and ~120 boundary contracts covering `net/http`, `encoding/json`, `database/sql`, `context`, `log/slog`, `os`, `flag`, `io`, `bufio`, `bytes`, `strings`, `fmt`, `sort`, `strconv`, `time`, `errors`, `regexp`, `crypto/sha256` and `encoding/hex`.
2. **Implicit pure-data contract**: any synchronous call to an external function whose signature uses only pure data (`D`, including `...D`/`...any` when arguments are `D`) and returns only `D`/`error` is admitted automatically (covering packages such as `math`, `math/bits`, `math/rand/v2`, `path/filepath`, `net/url`).
3. **Explicit manifest (`golemm.boundaries.json` or `-boundaries`)**: declares additional `opaque_types` and `contracts` for third-party packages or stdlib symbols outside the built-in registry.

Argument modes:
- `data`: pure data `D` only.
- `read`: pure data `D` or borrowed private handle `H` (e.g. `json.Marshal`); never allowed across `go`.
- `borrow`: private/confined handle `H` borrowed synchronously; never allowed across `go`.
- `channel` / `shared`: channel or thread-safe shared opaque handle `O_shr`; may cross `go` if `allow_spawn: true`.
- `callback`: top-level verified internal function (no closures, no bound methods); Lean proves the callback is in the verified function set (`callbacks_verified`).

Return modes: `none`, `data`, `error`, `fresh_handle`, `fresh_channel`, `fresh_shared`, and fallible pairs (`fallible_handle` / `fallible_channel` / `fallible_shared` paired with `error`, which remain uninitialized until `err == nil` is checked).

## Common boundary cases

| Code in a well-typed context | Outcome |
|---|---|
| `go worker(ctx, jobs, results)` with `context.Context` and channels | Accepted |
| `go mutate(p)` or `go process(buf)` with `*T` or `[]T` | S14 |
| `f, err := os.Open(p); if err != nil { return }; defer f.Close()` | Accepted (built-in S20 + fallible guard) |
| `f, err := os.Open(p); defer f.Close(); if err != nil { return }` | S20 (handle used before `err == nil`) |
| `err.Error()` without `if err != nil` | S09 |
| `mux.HandleFunc("GET /health", handleHealth)` (top-level function) | Accepted (`callback` verified in Lean) |
| `mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {})` | S20 (closures forbidden) |
| `raw, err := json.Marshal(payload)` on data struct or slice | Accepted (`read` mode) |
| `s[i]` after `s = append(s, v)` inside a guard | S15 (S18 invalidates `(i, s)`) |
| `external.Process(buf)` without `golemm.boundaries.json` | S20 (fail-closed) |
| `import "unsafe"` or reading `os.Args` | S02 / S20 |

The [regression cases](../internal/check/check_test.go), [production end-to-end tests](../main_test.go) and [running example](../examples/pipeline/main.go) are useful when changing a rule.
