# golemm 0.5 language reference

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
D = B | error | struct{} | O_val | [N]D | S_data
O_conf = opaque external confined handle (e.g. *os.File, http.ResponseWriter, *http.Request, *bytes.Buffer, *sql.Rows, context.CancelFunc)
S_conf = struct with ≥1 H field (or nested S_conf) and no uninitialized zero value
H = *D | *S_conf | []D | map[K]D | O_conf | S_conf
O_shr = opaque external thread-safe handle (e.g. context.Context, *http.ServeMux, *http.Server, *http.Client, *sql.DB, *slog.Logger, *sync.WaitGroup, *atomic.Int64, *regexp.Regexp, *gsync.Locked[T])
S_shr = immutable struct whose fields are all D or C (at least one C field)
C = chan D | <-chan D | chan<- D | chan H | <-chan H | chan<- H | O_shr | S_shr
T = D | H | C
~~~

**S05 · Layout.** `N` is a positive constant integer at most `2147483647`. `struct{}` is allowed as a pure zero-size signal payload (e.g. `chan struct{}`). Package-level named structs are classified automatically into three roles:
- `S_data`: fields of pure data `D` (struct tags such as `` `json:"name"` `` preserved); supports zero initialization (`var s S_data`).
- `S_conf` (Confined struct): contains one or more private handle fields (`[]D`, `map[K]D`, `*D`, `O_conf`, or nested `S_conf`); goroutine-confined like `H`. Zero initialization (`var s S_conf`) is rejected and every handle field must be explicitly initialized in composite literals (`S_conf{...}`) to preserve `NoNil`.
- `S_shr` (Shared struct): contains only `D` and `C` fields (at least one `C`, such as `*sql.DB`, `*slog.Logger`, `*atomic.Int64`, `chan struct{}`); fields are immutable after construction, zero initialization is rejected, every `C` field must be initialized at construction, and values of `S_shr` can safely cross goroutine boundaries and act as bound method callback receivers.

`DefinedBasic` is a package-level named basic type (e.g. `type OrderID int64`). `K` is any comparable scalar key type (`I`, `F`, `bool`, `string`, `DefinedBasic`, or `O_val`). `byte` (`uint8`) and `rune` (`int32`) are accepted. **Monomorphized generics** are supported for user structs, functions and methods (e.g. `Result[T]`, `WorkerPool[In, Out]`, `FilterOK[T]`), as well as stdlib/runtime generic packages (`slices.*`, `maps.*`, `pkg/gsync.Locked[T]`), with concrete instantiation depth bounded to 16. No type aliases (`type X = Y`), struct embedding, arbitrary interfaces, complex numbers, `uintptr` or variadic user functions.

**S06 · Transport.** A `D` value contains only pure data, recursively (`error`, `struct{}` and `O_val` are immutable value types). Copying a string may share immutable bytes. `H` (including `S_conf` and confined opaque handles `O_conf`) may alias within one goroutine only, except when **moved linearly** via `chan H` or an `ArgMode.move` boundary (see S21). Only `C` (channels of `D` or `H`, thread-safe shared opaque handles `O_shr`, `*gsync.Locked[T]`, and immutable Shared structs `S_shr`) may cross a goroutine boundary as a handle.

**S07 · Declarations.** At package scope use struct declarations, named basic types, single or grouped `const (...)` declarations (including `iota`), named functions, and methods on internal named types (`func (r S) M(...)` or `func (r *S) M(...)`). Multi-name parameter lists (`a, b int`) and multiple unnamed results (`(D, error)`) are supported. Synchronous calls and returns may carry `H` or `C`. Direct and mutual recursion are permitted. No `init` functions or named results.

**S08 · Assignment.** Types must match, subject to ordinary Go representability of untyped constants. Explicit scalar conversions (`float64(n)`, `uint(len(s))`, `OrderID(42)`) and `[]byte(s)` / `string(b)` conversions are supported.

## Expressions

Here `x`, `p`, `a`, `i`, `m`, `s` and `c` denote simple variables.

~~~text
e = literal | true | false | nil (error only) | constant | x | (e)
  | unary e | e binary e | T(e) | err.Error() (guarded)
  | len(x) | cap(x) | min(e,...) | max(e,...)
  | e.f | p.f | *p | a[j] | a[0] (guarded len(a) > 0) | m[e]
  | S{f: e, ...} | []D{e, ...} | map[K]D{k: v, ...} | &O_ctor{f: e, ...}
  | f(e,...) | recv.M(e,...) (single-return, non-fallible)
j = constant integer expression | i of type int
L = x | *p | p.f | a[j] | a[0] | L.f
r = e | new(D) | new(O_alloc) | make([]D, len [, cap]) | make(map[K]D [, hint])
  | make(chan D [, cap]) | []byte(e) | string(b)
  | append(s, e, ...) | copy(dst, src)
  | f(e,...) | recv.M(e,...) | cancel() | <-c
~~~

**S09 · Pure expressions.** Decimal, hex (`0x`), octal (`0o`), binary (`0b`), underscore-separated integers, floating-point, rune (`'A'`), raw and interpreted strings are allowed. `nil` is allowed **only** where an `error` value is expected (`return zero, nil`, `err != nil`, `err == nil`, struct `error` field, `error` parameter). Calling `err.Error()` requires a proven non-nil guard (`err != nil` on that error variable in the current branch). Unary operators are `! + - ^`; `&O_ctor{...}` is allowed only for audited opaque constructors (e.g. `&http.Server{...}`, `&http.Client{...}`). Binary operators are `+ - * / % << >> & | ^ &^ == != < <= > >= && ||` on data only. Integer `/` and `%` require a nonzero integer constant divisor **or** a variable guarded by `d != 0` / `0 != d` (including via short-circuit `d != 0 && a / d > 0` or after `if d == 0 { return ... }`); float `/` is allowed on `float32`/`float64`; shifts `<<` and `>>` require an unsigned RHS or a non-negative integer constant. `len` accepts array, slice, string or map variables; `cap` accepts array, slice or channel variables; `min` and `max` accept pure data. Slice literals (`[]D{...}`) and map literals (`map[K]D{...}`) are supported. Keyed struct literals may omit pure-data fields, but must explicitly initialize every handle field in `S_conf` or `S_shr`. Single-return, non-fallible internal and external calls may be nested in expressions (e.g. `r.URL.Query().Get("limit")`, `w.Header().Set(...)`, `strconv.Itoa(len(s))`).

**S10 · Reads.** Field names select direct struct fields, including `p.f` on a `*S` variable (implicit dereference lowered to `.deref`) and handle fields on `S_conf` / `S_shr`. Audited opaque fields (e.g. `r.Method`, `r.URL`, `r.URL.Path`, `r.Body`, `ticker.C`) and audited read-only globals (`sql.ErrNoRows`, `os.Stdout`, `http.DefaultClient`, etc.) are lowered as external boundary calls and recorded in the certificate; all other opaque fields and package globals remain rejected (`S20`). Index only array, slice or string variables under S15. String indexes read `uint8`. Single-result `m[k]` yields the zero value of `D` when absent; two-result `v, ok := m[k]` is supported on assignments. No slice reslicing (`s[a:b]`) or arbitrary address-taking (`&x`).

**S11 · Writes.** `L` must be writable. String bytes are immutable. Fields of `S_shr` are immutable after construction. Handle fields of `S_conf` may be replaced with initialized handles (`b.Items = []int{1}`). Replace an `H` or `C` descriptor only as a whole variable or `S_conf` field. Map entries are written via `m[k] = e`, `m[k] op= e`, `m[k]++`/`--`, `delete(m, k)` or `clear(m)`.

**S12 · Effects.** Constructor and effect forms of `r` occur as initializers or assignment right sides (single-return, non-fallible calls and composite literals may also appear nested in expressions). `new(T)` supports pure data `D` and allocatable opaque handles (`sync.WaitGroup`, `atomic.Int64`, `atomic.Int32`, `atomic.Uint64`, `atomic.Bool`, `bytes.Buffer`, `strings.Builder`). `make([]D, len [, cap])` accepts non-negative integer constants (`cap >= len`, up to `2147483647`) or a single dynamic unsigned length `make([]D, u)`. `make(map[K]D, hint)` and `make(chan D, cap)` accept a non-negative constant or unsigned integer. `append` accepts one or more data elements. `copy(dst, src)` copies between slices (or string into `[]byte`). Multi-return calls may be forwarded directly in `return f(...)`. `context.CancelFunc` values may be called or deferred (`defer cancel()`). Internal method calls must match the declared receiver type without implicit addressing (`p.M()` for `*S`, `v.M()` for `S`).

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

**S13 · Initialization and control.** Short declarations introduce new variables (or redeclare at least one new variable in multi-assign). Only `D` may use implicit zero initialization. Every `H` or `C` comes from a valid constructor, copy, argument or validated call result. Compound assignments (`+=`, `-=`, `*=`, `&=`, `|=`, `^=`, `&^=`, `<<=`, `>>=`, `/=`, `%=`) and `++`/`--` work on variables, struct fields, dereferenced pointers, array/slice elements and map entries. `defer` is allowed at function scope and rejected inside loops. Unlabeled `break` and `continue` are allowed inside loops (including inside `select` within a loop). Multi-value assignments support calls, `v, ok := m[k]`, and `v, ok := <-ch` (for both `chan D` and linear `chan H`), with `_` to discard unwanted results. **Pure/shared closures** (`func(...) { ... }`) are supported as callback arguments when every captured variable is effectively final (never mutated) and has role `D` or `C` (never `H`); each closure is lambda-lifted to a verified internal function. No labeled breaks, `fallthrough`, `goto`, `panic` or `recover`.

**S14 · Concurrency.** Launch only a named function (no results) with parameters of type `D` or `C` (channels, `*gsync.Locked[T]`, `O_shr` and `S_shr`). Private handles (`*D`, `[]D`, `map[K]D`, `O_conf`, `S_conf`) can never cross `go` or be captured by a closure; to hand a private handle to another goroutine, transfer exclusive ownership through a `chan H` (S21) or wrap it in `gsync.NewLocked(state)`. Directional channels (`<-chan T`, `chan<- T`), `close(ch)`, `for v := range ch`, `v, ok := <-ch` and non-empty `select` (with channel send/receive/default) are supported.

## Bounds, fallible handles and verdict

**S15 · Index proof.** A fact `(i, a)` means `0 <= i && i < len(a)` at that point (also recognized as `i >= 0 && i < len(a)` and `i >= 0 && len(a) > i`). Constant indices are accepted for arrays within their static length, and index `0` is accepted on a slice or string under a proven non-empty guard (`len(a) > 0`, `0 < len(a)`, `len(a) != 0`, `len(a) >= 1`, or straight-line after `if len(a) == 0 { return ... }`). An `int` variable requires the exact current pair.

**S16 · Branches, switch and select.** `if [init;] cond` supports `else if` chains and recognizes:
- Bounds guards (`0 <= i && i < len(a)`, `i >= 0 && len(a) > i`, etc.) and non-empty guards (`len(a) > 0`, `len(a) != 0`, `len(a) >= 1`, or continuation after `if len(a) == 0 { return ... }`).
- Non-zero divisor guards (`d != 0`, `0 != d`, or continuation after `if d == 0 { return ... }`).
- Error guards `err != nil` and `err == nil`: prove `err` non-nil for `err.Error()` in the `!= nil` branch, and activate pending **fallible handles** (e.g. `f` from `f, err := os.Open(...)`) on the `err == nil` path—including straight-line continuation after `if err != nil { return ... }`.

`switch` (with optional init and tag) and non-empty `select` discard bounds facts at the join.

**S17 · Loops.** Incoming bounds are dropped before loop entry. Supported loop forms:
- Counted `for i := 0; i < len(a); i++` (establishes `(i, a)` and locks counter `i`).
- Condition `for cond` (recognizes `0 <= i && i < len(a)` and equivalent operand orders).
- General 3-clause `for init; cond; post` and infinite `for {}`.
- `for range` over slices, arrays, strings, maps, channels (`for v := range ch`) and integers (`for i := range n`).

**S18 · Invalidation.** Check operands and destinations before changing variables. Rebinding an index or base kills every bounds and non-empty fact mentioning it; rebinding a divisor kills its non-zero fact; rebinding an error or pending handle clears the associated guard/pending entry.

**S19 · Positive evidence and formal front-end validation.** Accept only a complete derivation for the exact module snapshot and boundary manifest. Independently of `internal/check`, [internal/frontend](../internal/frontend/frontend.go) exports the raw Go-subset AST to Lean, where `Golemm.Frontend.func_translation_valid` (sharded per function) and `Golemm.Frontend.translation_valid` prove that the AST passes front-end checking (including fallible-handle activation derived directly from boundary declarations, non-zero divisor guards, defer/callback checks, and concurrency confinement) and lowers identically to the function plans, call table and external calls emitted by the Go analyzer.

## Trust boundaries

**S20 · External call contracts and stdlib registry.** External packages (Go standard library and third-party modules) are trusted dependencies whose implementations are not analyzed by golemm. Cross-package writes of external package variables and reads of unaudited globals are rejected. External base/value constants (e.g. `http.StatusOK`, `time.Second`, `math.MaxInt32`) and audited read-only globals (`sql.ErrNoRows`, `os.Stdout`, `http.DefaultClient`, etc.) are allowed. Every external call, opaque field read and opaque constructor must satisfy a boundary contract from one of three sources:

1. **Built-in audited stdlib & `pkg/gsync` registry** ([internal/loader/stdlib.go](../internal/loader/stdlib.go)): ships pre-audited opaque types (`value`, `confined`, `shared`, `allocatable`), audited opaque fields, read-only globals, opaque constructors (`&http.Server{}`, `&http.Client{}`, `&http.Transport{}`, `&tls.Config{}`) and contracts covering `github.com/myrk-kale/golemm/pkg/gsync`, `net`, `net/http`, `net/url`, `crypto/tls`, `crypto/x509`, `crypto/sha1`, `crypto/sha256`, `crypto/hmac`, `hash`, `encoding/binary`, `encoding/json`, `encoding/base64`, `encoding/csv`, `encoding/hex`, `compress/gzip`, `database/sql`, `context`, `log/slog`, `os`, `os/signal`, `io`, `io/fs`, `path/filepath`, `flag`, `bufio`, `bytes`, `strings`, `fmt`, `sort`, `slices`, `maps`, `strconv`, `time`, `errors`, `regexp`, `sync` and `sync/atomic`.
2. **Verified dependency certificates (`-dep-cert` or auto-discovered `golemm.cert.json`)**: external Go packages carrying a valid `golemm/0.5` certificate (verified fail-closed for matching source digests, profile, Go toolchain and Lean `TheoryID`) expose their verified `exports` automatically as trusted contracts without manual boundary manifests.
3. **Implicit pure-data contract**: any synchronous call to an external function whose signature uses only pure data (`D`, including `...D`/`...any` when arguments are `D`) and returns only `D`/`error` is admitted automatically (covering packages such as `math`, `math/bits`, `math/rand/v2`, `path/filepath`).
4. **Explicit manifest (`golemm.boundaries.json` or `-boundaries`)**: declares additional `opaque_types`, `opaque_fields`, `opaque_constructors` (supporting `data`, `read`, `borrow`, `move`, `channel`/`shared` and `callback` fields, e.g. `&cobra.Command{RunE: ...}`) and `contracts` for third-party packages outside the built-in registry. `golemm boundaries init` scaffolds a draft manifest with `"review_required": true` on every generated entry; `golemm check` rejects any manifest containing `"review_required": true` (fail-closed) until a human reviews and removes the flag.

Argument modes:
- `data`: pure data `D` only.
- `read`: pure data `D` or borrowed private handle `H` (e.g. `json.Marshal`); never allowed across `go`.
- `borrow`: private/confined handle `H` borrowed synchronously; never allowed across `go`.
- `move`: uniquely owned private handle `H` whose ownership is permanently consumed by the callee (e.g. `gsync.NewLocked(state)`); rejected if aliased or reused after the call (`S21`).
- `channel` / `shared`: channel, thread-safe shared opaque handle `O_shr`, `*gsync.Locked[T]`, or immutable Shared struct `S_shr`; may cross `go` if `allow_spawn: true`.
- `callback`: top-level verified internal function, bound method on a value (`D`) or Shared (`S_shr`) receiver, **or** pure/shared closure capturing only effectively-final `D`/`C` variables; Lean proves callback membership (`callbacks_verified`) and zero private capture (`methodCallback_no_private_capture`, `closureCallback_no_private_capture`).

Return modes: `none`, `data`, `error`, `fresh_handle`, `fresh_channel`, `fresh_shared`, and fallible pairs (`fallible_handle` / `fallible_channel` / `fallible_shared` paired with `error`, which remain uninitialized until `err == nil` is checked).

**S21 · Linear ownership and move semantics.** Sending a private handle `h` on a channel (`ch <- h`, including inside `select`) or passing it to an `ArgMode.move` boundary (such as `gsync.NewLocked(h)`) requires `h` to be **uniquely owned** (freshly allocated or received via linear channel move, with no surviving local alias—borrowed parameters and aliased variables are rejected). The move consumes `h` via `.move` / `.transferOut` in the formal effect model; any subsequent read, write, send or return of `h` on that path is rejected with `S21` (`use of moved handle`), and `h` is retired in Lean (`sendMove_consumes_handle`, `noUseAfterMove`, `noMoveAfterAlias`). Receiving from `chan H` (`h := <-ch`, `h, ok := <-ch`, `for h := range ch`) yields a fresh, uniquely owned handle in the receiving goroutine (`.recvMove`).

## Common boundary cases

| Code in a well-typed context | Outcome |
|---|---|
| `go worker(ctx, jobs, results)` with `context.Context` and channels | Accepted |
| `go mutate(p)` or `go process(buf)` with `*T` or `[]T` | S14 |
| `ch <- buf` (unique `[]byte` transferred over `chan []byte`, not used after) | Accepted (S21 linear move) |
| `ch <- buf; _ = buf[0]` (use after linear channel move) | S21 (use of moved handle) |
| `alias := buf; ch <- buf` (sending aliased handle over `chan []byte`) | S21 (handle not uniquely owned) |
| `st := gsync.NewLocked(initState); st.With(func(s *State) { ... })` | Accepted (`pkg/gsync` + move + pure closure) |
| `st.With(func(s *State) { _ = localSlice[0] })` (closure captures `H`) | S14 (private handle capture) |
| `f, err := os.Open(p); if err != nil { return }; defer f.Close()` | Accepted (built-in S20 + fallible guard) |
| `f, err := os.Open(p); defer f.Close(); if err != nil { return }` | S20 (handle used before `err == nil`) |
| `err.Error()` without `if err != nil` | S09 |
| `mux.HandleFunc("GET /health", app.handleHealth)` (bound method on `S_shr`) | Accepted (`callback` verified in Lean) |
| `raw, err := json.Marshal(payload)` on data struct or slice | Accepted (`read` mode) |
| `s[i]` after `s = append(s, v)` inside a guard | S15 (S18 invalidates `(i, s)`) |
| `external.Process(buf)` without `golemm.boundaries.json` or `-dep-cert` | S20 (fail-closed) |
| `import "unsafe"` or reading `os.Args` | S02 / S20 |

The [regression cases](../internal/check/check_test.go), [production end-to-end tests](../main_test.go) and [running example](../examples/pipeline/main.go) are useful when changing a rule.
