package check

import (
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

const linux = "linux/amd64"

func write(t testing.TB, dir, name, src string) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
}
func analyze(t testing.TB, src string) (Evidence, error) {
	t.Helper()
	dir := t.TempDir()
	write(t, dir, "main.go", "package main\n"+src+"\n")
	return Analyze(dir, linux)
}

func TestReject(t *testing.T) {
	cases := []struct{ name, rule, src string }{
		{"importUnsafe", "S02", `import "unsafe";func main(){_ = unsafe.Sizeof(1)}`},
		{"importBlank", "S02", `import _ "os";func main(){}`},
		{"importDot", "S02", `import . "fmt";func main(){Println(1)}`},
		{"extGlobalVar", "S20", `import "os";func main(){x:=os.Args; _ = x}`},
		{"extGlobalWrite", "S20", `import "os";func main(){s:=make([]string, 0); os.Args = s}`},
		{"extMutableHandle", "S20", `import "bytes";func main(){s:=make([]byte,2);r:=bytes.ToUpper(s);_ = r}`},
		{"extAnyHandle", "S20", `import "fmt";func main(){p:=new(int);fmt.Println(p)}`},
		{"extReturnHandle", "S20", `import "bytes";func main(){s:=make([]byte,2);r:=bytes.Repeat(s,2);_ = r}`},
		{"extGoSpawn", "S20", `import "fmt";func main(){go fmt.Println("hi")}`},
		{"useFallibleBeforeCheck", "S20", `import "os";func main(){f, err := os.Open("x"); defer f.Close(); if err != nil { return }}`},
		{"unguardedErrMsg", "S09", `import "errors";func main(){err := errors.New("boom"); s := err.Error(); _ = s}`},
		{"opaqueFieldAccess", "S20", `import "net/http";func f(r *http.Request){x := r.Method; _ = x};func main(){}`},
		{"opaqueDeref", "S05", `import "os";func f(a *os.File){x := *a; _ = x};func main(){}`},
		{"closureCallback", "S20", `import "net/http";func main(){mux := http.NewServeMux(); mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request){})}`},
		{"boundMethodCallback", "S20", `import "net/http";type S struct{x int};func (s S) h(w http.ResponseWriter, r *http.Request){};func main(){mux := http.NewServeMux(); var s S; mux.HandleFunc("/", s.h)}`},
		{"global", "S02", `var x int;func main(){x++}`},
		{"init", "S07", `func init(){};func main(){}`},
		{"directive", "S02", "//go:build linux\nfunc main(){}"},
		{"comment", "S02", "/* ok */func main(){}"},
		{"missingMain", "S02", `func f(){}`},
		{"badSyntax", "S03", `func main( {`},
		{"typeError", "S03", `func main(){x:=true;x++}`},
		{"blankSingle", "S04", `func main(){_ = 2}`},
		{"shadow", "S04", `func main(){x:=1;{x:=2;x++};x++}`},
		{"builtin", "S04", `func main(){len:=1;len++}`},
		{"alias", "S05", `type X = int;func main(){}`},
		{"field", "S05", `type A struct {p *int};func main(){}`},
		{"nested", "S05", `type A struct{p [2][]int};func main(){}`},
		{"interface", "S05", `func f(a interface{}){};func main(){}`},
		{"unsafeInteger", "S05", `func f(p uintptr){};func main(){}`},
		{"nil", "S05", `func main(){var p *int; *p=1}`},
		{"nilRebind", "S09", `func main(){p:=new(int);p=nil;*p=2}`},
		{"privateMessage", "S05", `func f(c chan []int){};func main(){}`},
		{"oversize", "S05", `func main(){s:=make([]int,2147483648);s[0]=2}`},
		{"badMakeCap", "S03", `func main(){s:=make([]int,4,2);_ = s}`},
		{"badDynamicMake", "S12", `func f(n int){s:=make([]int,n);_ = s};func main(){}`},
		{"empty", "S05", `type A struct{};func main(){}`},
		{"generic", "S07", `func f[T any](x T){};func main(){}`},
		{"receiverMismatch", "S12", `type A struct{x int};func (a A) g(){};func main(){p:=new(A);p.g()}`},
		{"shiftSignedVar", "S09", `func f(n int)int{return 1<<n};func main(){}`},
		{"division", "S09", `func f(x int)int{return 4/x};func main(){}`},
		{"address", "S09", `func main(){x:=2;p:=&x;*p=3}`},
		{"slice", "S09", `func main(){s:=make([]int,3);s=s[:]}`},
		{"lenPointer", "S09", `func f(p *[2]int)int{return len(p)};func main(){}`},
		{"newValue", "S12", `func main(){p:=new(1);*p=1}`},
		{"deferInLoop", "S13", `func f(){};func main(){for i:=0;i<2;i++{defer f()}}`},
		{"emptySelect", "S16", `func main(){select{}}`},
		{"breakOutsideLoop", "S16", `func main(){switch 1 { case 1: break }}`},
		{"closure", "S12", `func main(){go func(){}()}`},
		{"race", "S14", `func f(p *int){*p=1};func main(){p:=new(int);go f(p);*p=2}`},
		{"sliceEscape", "S14", `func f(s []int){};func main(){s:=make([]int,1);go f(s)}`},
		{"mapEscape", "S14", `func f(m map[int]int){};func main(){m:=make(map[int]int);go f(m)}`},
		{"constantSlice", "S15", `func main(){s:=make([]int,1);s[0]=1}`},
		{"unreachable", "S15", `func f(s []int,i int){if false{s[i]=1}};func main(){}`},
		{"negative", "S15", `func f(s []int,i int){if i<len(s){s[i]=1}};func main(){}`},
		{"mismatch", "S15", `func f(s []int,t []int,i int){if 0<=i&&i<len(s){t[i]=1}};func main(){}`},
		{"counter", "S17", `func f(s []int){for i:=0;i<len(s);i++{i++}};func main(){}`},
		{"hiddenCounter", "S17", `func f(s []int){for i:=0;i<len(s);i++{if true{i=4}}};func main(){}`},
		{"stale", "S15", `func f(s []int,i int){if 0<=i&&i<len(s){s=make([]int,0);s[i]=1}};func main(){}`},
		{"receive", "S15", `func f(s []int,i int,c chan int){if 0<=i&&i<len(s){i=<-c;s[i]=1}};func main(){}`},
		{"join", "S15", `func f(s []int,i int){if 0<=i&&i<len(s){if true{};s[i]=1}};func main(){}`},
		{"insideKey", "S15", `func f(m map[int]int,s []int,i int){m[s[i]]=2};func main(){}`},
		{"inCondition", "S15", `func f(s []int,i int){if 0<=i&&i<len(s)&&s[i]>0{}};func main(){}`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out, err := analyze(t, tc.src)
			var d Diagnostic
			if !errors.As(err, &d) || d.Rule != tc.rule || len(out.Functions) != 0 {
				t.Fatalf("want %s, got %v", tc.rule, err)
			}
		})
	}
}

func TestAccepted(t *testing.T) {
	for _, src := range []string{
		`func main(){}`,
		`func f(x int)int{if x==0{return 1};n:=f(x-1);return n*x};func main(){}`,
		`const (a = iota; b; c); func main(){var arr [3]int; arr[c] = a + b}`,
		`func f(s string,i int)uint8{if 0<=i&&i<len(s){return s[i]};return 0};func main(){}`,
		`func f(p *int)*int{q:=p;*q=*q+1;return q};func main(){p:=new(int);q:=f(p);*q=3}`,
		`func f(s []int){for i:=0;i<len(s);i++{s[i]=1;s=make([]int,0)}};func main(){}`,
		`func f(s []int,i int){for 0<=i&&i<len(s){s[i]=3;i++}};func main(){}`,
		`func f(x int){};func main(){p:=new(int);go f(*p)}`,
		`type A struct{Foo int ` + "`json:\"foo\"`" + `; Bar string}; func (a A) Sum() int { return a.Foo }; func (a *A) Bump() { a.Foo += 1 }; func main(){p:=new(A); p.Foo=2; p.Bump(); v:=*p; x:=v.Sum(); if x > 0 {}}`,
		`type OrderID int64; func pair(a, b int) (int, error) { return a + b, nil }; func main(){id := OrderID(42); sum, err := pair(int(id), 1); if err != nil { s := err.Error(); if len(s) > 0 {} }; if sum > 0 {}}`,
		`func main(){x := 0x10_00; y := 0b1010; z := 0o77; ch := 'A'; f := 3.14 / 2.0; u := uint(2); sh := x << u; sh += y + z + int(ch) + int(f); if min(sh, 10) <= max(sh, 10) {}}`,
		`func main(){var n int=2; n--; m:=make(map[string]int, 4); m["x"]=n; v, ok := m["x"]; if ok { m["x"] += v }; delete(m, "x"); clear(m)}`,
		`func main(){u := uint(4); s := make([]byte, u); s = append(s, 'a', 'b'); t := make([]byte, 0, 8); t = append(t, 'c'); n := copy(s, t); str := string(s); raw := []byte(str); if cap(t) >= n && len(raw) > 0 {}}`,
		`func sendOnly(out chan<- int) { out <- 1; close(out) }; func recvOnly(in <-chan int) int { v, ok := <-in; if ok { return v }; return 0 }; func main(){ch := make(chan int, 1); go sendOnly(ch); x := recvOnly(ch); if x > 0 {}}`,
		`func main(){ch := make(chan int, 2); ch <- 1; ch <- 2; close(ch); sum := 0; for v := range ch { sum += v }; for i := range 3 { sum += i }; for k := 0; k < 5; k += 2 { if k == 2 { continue }; if k > 3 { break }; sum += k }; if sum > 0 {}}`,
		`func main(){if x := 3; x == 1 { x++ } else if x == 2 { x += 2 } else { switch y := x; y { case 3, 4: y++; default: y-- } }}`,
		`import "time"; func main(){ch := make(chan int, 1); ch <- 7; timeout := time.After(time.Second); select { case v := <-ch: if v > 0 {}; case <-timeout: default: }}`,
		`import ("encoding/json"; "os"; "sort"; "strings"); type Item struct{ Name string ` + "`json:\"name\"`" + ` }; func main(){s := make([]int, 0); s = append(s, 3, 1, 2); sort.Ints(s); parts := strings.Split("a,b", ","); if len(parts) > 0 {}; raw, err := json.Marshal(Item{Name: "ok"}); if err != nil { return }; if len(raw) > 0 {}; f, openErr := os.Open("x"); if openErr != nil { return }; defer f.Close()}`,
		`import "fmt"; func main(){fmt.Println("ok", 42)}`,
		`import ("math"; "strconv"; "strings"); func main(){raw:=strconv.Itoa(math.MaxInt32); s:=strings.ToUpper(raw); if len(s) > 0 {}}`,
	} {
		if _, err := analyze(t, src); err != nil {
			t.Errorf("%s: %v", src, err)
		}
	}
}

func TestBoundaryContracts(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, "main.go", `package main
import "bytes"
func main() {
	s := []byte("hello,world")
	upper := bytes.ToUpper(s)
	rep := bytes.Repeat(upper, 2)
	if len(rep) > 0 {
	}
}
`)
	// Without contracts, bytes.ToUpper and bytes.Repeat (not in built-in stdlib) must be rejected with S20.
	if _, err := Analyze(dir, linux); err == nil || !strings.Contains(err.Error(), "S20") {
		t.Fatalf("expected S20 rejection without contracts, got %v", err)
	}
	// With explicit contracts, both are accepted and recorded in Evidence.
	write(t, dir, "golemm.boundaries.json", `{
  "contracts": [
    {"package": "bytes", "symbol": "ToUpper", "args": ["borrow"], "returns": ["fresh_handle"]},
    {"package": "bytes", "symbol": "Repeat", "args": ["borrow", "data"], "returns": ["fresh_handle"]}
  ]
}`)
	ev, err := Analyze(dir, linux)
	if err != nil {
		t.Fatalf("expected acceptance with boundary contracts: %v", err)
	}
	if len(ev.Dependencies) != 1 || len(ev.Boundaries) != 2 || len(ev.ExternalCalls) != 2 || ev.BoundaryFileSHA256 == "" {
		t.Fatalf("incomplete boundary evidence: deps=%d boundaries=%d calls=%d sha=%q",
			len(ev.Dependencies), len(ev.Boundaries), len(ev.ExternalCalls), ev.BoundaryFileSHA256)
	}
	// A contract combining borrow + allow_spawn must be rejected fail-closed.
	write(t, dir, "golemm.boundaries.json", `{
  "contracts": [
    {"package": "bytes", "symbol": "ToUpper", "args": ["borrow"], "returns": ["fresh_handle"], "allow_spawn": true}
  ]
}`)
	if _, err := Analyze(dir, linux); err == nil || !strings.Contains(err.Error(), "S20") {
		t.Fatalf("expected S20 rejection for allow_spawn with borrow, got %v", err)
	}
}

func TestLibraryPackageAndFiles(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, "main.go", "package main; func main(){f()}")
	write(t, dir, "helper_utils.go", "package main; func f(){}")
	// *_test.go files are ignored during production package verification.
	write(t, dir, "helper_test.go", "package main; import \"testing\"; func TestX(t *testing.T){}")
	a, err := Analyze(dir, linux)
	if err != nil {
		t.Fatal(err)
	}
	b, err := Analyze(dir, linux)
	if err != nil || !reflect.DeepEqual(a, b) || len(a.Calls) != 1 || len(a.Sources) != 2 {
		t.Fatalf("non-deterministic analysis: %v (sources=%d)", err, len(a.Sources))
	}
	if _, err := Analyze(dir, "linux/386"); err == nil {
		t.Error("accepted unknown target")
	}
	for _, file := range []string{"a_linux.go", "a_arm64.go", ".other.go", "lib.s", "x.syso"} {
		write(t, dir, file, "package main")
		if _, err := Analyze(dir, linux); err == nil || !strings.Contains(err.Error(), "S02") {
			t.Errorf("%s: %v", file, err)
		}
		if err := os.Remove(filepath.Join(dir, file)); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink("helper_utils.go", filepath.Join(dir, "link.go")); err != nil {
		t.Fatal(err)
	}
	if _, err := Analyze(dir, linux); err == nil {
		t.Fatal("accepted symlink")
	}

	// Non-main library package without func main() must be accepted.
	libDir := t.TempDir()
	write(t, libDir, "mathlib.go", "package mathlib\n\nfunc Add(a, b int) int { return a + b }\n")
	ev, err := Analyze(libDir, linux)
	if err != nil {
		t.Fatalf("library package rejected: %v", err)
	}
	if len(ev.Functions) != 1 {
		t.Fatalf("expected 1 function in library package, got %d", len(ev.Functions))
	}
}

func FuzzSource(f *testing.F) {
	for _, s := range []string{
		"func main(){}",
		"func f(s []int, i int){s[i]=3};func main(){}",
		"func main(){go main()}",
		"func main(){for i := range 3 { switch i { case 1: continue; default: break } }}",
	} {
		f.Add(s)
	}
	f.Fuzz(func(t *testing.T, s string) {
		e, err := analyze(t, s)
		if err == nil && (len(e.Functions) == 0 || len(e.Sources) != 1) {
			t.Fatal("incomplete positive result")
		}
	})
}
