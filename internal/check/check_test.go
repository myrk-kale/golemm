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
		{"extMutableHandle", "S20", `import "sort";func main(){s:=make([]int,2);sort.Ints(s)}`},
		{"extAnyHandle", "S20", `import "fmt";func main(){p:=new(int);fmt.Println(p)}`},
		{"extReturnHandle", "S20", `import "strings";func main(){parts:=strings.Split("a,b",",");_ = parts}`},
		{"extGoSpawn", "S20", `import "fmt";func main(){go fmt.Println("hi")}`},
		{"global", "S02", `var x int;func main(){x++}`},
		{"init", "S07", `func init(){};func main(){}`},
		{"directive", "S02", "//go:build linux\nfunc main(){}"},
		{"comment", "S02", "/* ok */func main(){}"},
		{"missingMain", "S02", `func f(){}`},
		{"badSyntax", "S03", `func main( {`},
		{"typeError", "S03", `func main(){x:=true;x++}`},
		{"blank", "S04", `func main(){_ = 2}`},
		{"shadow", "S04", `func main(){x:=1;{x:=2;x++};x++}`},
		{"builtin", "S04", `func main(){len:=1;len++}`},
		{"alias", "S05", `type X = int;func main(){}`},
		{"named", "S05", `type X int;func main(){}`},
		{"field", "S05", `type A struct {p *int};func main(){}`},
		{"nested", "S05", `type A struct{p [2][]int};func main(){}`},
		{"interface", "S05", `func f(a interface{}){};func main(){}`},
		{"byte", "S05", `func f(b byte){};func main(){}`},
		{"unsafeInteger", "S05", `func f(p uintptr){};func main(){}`},
		{"nil", "S05", `func main(){var p *int; *p=1}`},
		{"nilRebind", "S09", `func main(){p:=new(int);p=nil;*p=2}`},
		{"privateMessage", "S05", `func f(c chan []int){};func main(){}`},
		{"oversize", "S05", `func main(){s:=make([]int,2147483648);s[0]=2}`},
		{"nonliteral", "S05", `func main(){s:=make([]int,1+1);s[0]=2}`},
		{"empty", "S05", `type A struct{};func main(){}`},
		{"generic", "S07", `func f[T any](x T){};func main(){}`},
		{"method", "S07", `type A struct{x int};func(a A) g(){};func main(){}`},
		{"manyReturns", "S07", `func f()(int,int){return 0,0};func main(){}`},
		{"conversion", "S12", `func main(){x:=int(1);x++}`},
		{"hex", "S09", `func main(){x:=0x10;x++}`},
		{"shift", "S09", `func main(){x:=1<<2;x++}`},
		{"division", "S09", `func f(x int)int{return 4/x};func main(){}`},
		{"implicit", "S10", `type A struct{x int};func main(){a:=new(A);a.x=3}`},
		{"address", "S09", `func main(){x:=2;p:=&x;*p=3}`},
		{"slice", "S09", `func main(){s:=make([]int,3);s=s[:]}`},
		{"lenPointer", "S09", `func f(p *[2]int)int{return len(p)};func main(){}`},
		{"newValue", "S12", `func main(){p:=new(1);*p=1}`},
		{"capacity", "S12", `func main(){s:=make([]int,0,2);s=append(s,1)}`},
		{"appendMany", "S12", `func main(){s:=make([]int,0);s=append(s,1,2)}`},
		{"close", "S12", `func main(){c:=make(chan int);close(c)}`},
		{"compound", "S13", `func main(){x:=1;x+=1}`},
		{"defer", "S13", `func f(){};func main(){defer f()}`},
		{"range", "S13", `func main(){for range 2{}}`},
		{"closure", "S12", `func main(){go func(){}()}`},
		{"race", "S14", `func f(p *int){*p=1};func main(){p:=new(int);go f(p);*p=2}`},
		{"sliceEscape", "S14", `func f(s []int){};func main(){s:=make([]int,1);go f(s)}`},
		{"mapEscape", "S14", `func f(m map[int]int){};func main(){m:=make(map[int]int);go f(m)}`},
		{"constantSlice", "S15", `func main(){s:=make([]int,1);s[0]=1}`},
		{"unreachable", "S15", `func f(s []int,i int){if false{s[i]=1}};func main(){}`},
		{"negative", "S15", `func f(s []int,i int){if i<len(s){s[i]=1}};func main(){}`},
		{"mismatch", "S15", `func f(s []int,t []int,i int){if 0<=i&&i<len(s){t[i]=1}};func main(){}`},
		{"ifInit", "S16", `func main(){if x:=1;x>0{}}`},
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
		`const n int = 2;func main(){var a [3]int;a[n]=n/2}`,
		`func f(s string,i int)uint8{if 0<=i&&i<len(s){return s[i]};return 0};func main(){}`,
		`func f(p *int)*int{q:=p;*q=*q+1;return q};func main(){p:=new(int);q:=f(p);*q=3}`,
		`func f(s []int){for i:=0;i<len(s);i++{s[i]=1;s=make([]int,0)}};func main(){}`,
		`func f(s []int,i int){for 0<=i&&i<len(s){s[i]=3;i++}};func main(){}`,
		`func f(x int){};func main(){p:=new(int);go f(*p)}`,
		`type A struct{foo int;bar string};func main(){p:=new(A);(*p).foo=2;(*p).bar="x"}`,
		`func main(){var n int=2;n--;m:=make(map[string]int);m["x"]=n;n=m["absent"]}`,
		`func main(){for {}}`,
		`import "fmt";func main(){fmt.Println("ok", 42)}`,
		`import ("math"; "strconv"; "strings");func main(){raw:=strconv.Itoa(math.MaxInt32); s:=strings.ToUpper(raw); if len(s) > 0 {}}`,
	} {
		if _, err := analyze(t, src); err != nil {
			t.Errorf("%s: %v", src, err)
		}
	}
}

func TestBoundaryContracts(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, "main.go", `package main
import (
	"sort"
	"strings"
)
func main() {
	s := make([]int, 0)
	s = append(s, 3)
	s = append(s, 1)
	sort.Ints(s)
	parts := strings.Split("a,b", ",")
	for i := 0; i < len(parts); i++ {
		part := parts[i]
		if len(part) > 0 {
		}
	}
}
`)
	// Without contracts, both sort.Ints(s) and strings.Split must be rejected with S20.
	if _, err := Analyze(dir, linux); err == nil || !strings.Contains(err.Error(), "S20") {
		t.Fatalf("expected S20 rejection without contracts, got %v", err)
	}
	// With explicit contracts, both are accepted and recorded in Evidence.
	write(t, dir, "golemm.boundaries.json", `{
  "contracts": [
    {"package": "sort", "symbol": "Ints", "args": ["borrow"], "return": "none"},
    {"package": "strings", "symbol": "Split", "args": ["data", "data"], "return": "fresh_handle"}
  ]
}`)
	ev, err := Analyze(dir, linux)
	if err != nil {
		t.Fatalf("expected acceptance with boundary contracts: %v", err)
	}
	if len(ev.Dependencies) != 2 || len(ev.Boundaries) != 2 || len(ev.ExternalCalls) != 2 || ev.BoundaryFileSHA256 == "" {
		t.Fatalf("incomplete boundary evidence: deps=%d boundaries=%d calls=%d sha=%q",
			len(ev.Dependencies), len(ev.Boundaries), len(ev.ExternalCalls), ev.BoundaryFileSHA256)
	}
	// A contract combining borrow + allow_spawn must be rejected fail-closed.
	write(t, dir, "golemm.boundaries.json", `{
  "contracts": [
    {"package": "sort", "symbol": "Ints", "args": ["borrow"], "return": "none", "allow_spawn": true}
  ]
}`)
	if _, err := Analyze(dir, linux); err == nil || !strings.Contains(err.Error(), "S20") {
		t.Fatalf("expected S20 rejection for allow_spawn with borrow, got %v", err)
	}
}

func TestFiles(t *testing.T) {
	dir := t.TempDir()
	write(t, dir, "main.go", "package main; func main(){f()}")
	write(t, dir, "other.go", "package main; func f(){}")
	a, err := Analyze(dir, linux)
	if err != nil {
		t.Fatal(err)
	}
	b, err := Analyze(dir, linux)
	if err != nil || !reflect.DeepEqual(a, b) || len(a.Calls) != 1 || len(a.Sources) != 2 {
		t.Fatalf("non-deterministic analysis: %v", err)
	}
	if _, err := Analyze(dir, "linux/386"); err == nil {
		t.Error("accepted unknown target")
	}
	for _, file := range []string{"a_test.go", "a_linux.go", ".other.go", "lib.s", "x.syso"} {
		write(t, dir, file, "package main")
		if _, err := Analyze(dir, linux); err == nil || !strings.Contains(err.Error(), "S02") {
			t.Errorf("%s: %v", file, err)
		}
		if err := os.Remove(filepath.Join(dir, file)); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.Symlink("other.go", filepath.Join(dir, "link.go")); err != nil {
		t.Fatal(err)
	}
	if _, err := Analyze(dir, linux); err == nil {
		t.Fatal("accepted symlink")
	}
}

func FuzzSource(f *testing.F) {
	for _, s := range []string{"func main(){}", "func f(s []int, i int){s[i]=3};func main(){}", "func main(){go main()}"} {
		f.Add(s)
	}
	f.Fuzz(func(t *testing.T, s string) {
		e, err := analyze(t, s)
		if err == nil && (len(e.Functions) == 0 || len(e.Sources) != 1) {
			t.Fatal("incomplete positive result")
		}
	})
}
