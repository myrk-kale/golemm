package frontend

import (
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/myrk-kale/golemm/internal/loader"
)

func TestBuildDeterministicAndPreservesSyntax(t *testing.T) {
	dir := t.TempDir()
	src := `package main

import (
	"fmt"
	"net/http"
	"os"
	"strings"
)

func handleRoot(w http.ResponseWriter, r *http.Request) {
	w.WriteHeader(http.StatusOK)
}

func worker(n int, out chan<- int) {
	out <- n + 1
	close(out)
}

func main() {
	out := make(chan int, 1)
	go worker(1, out)
	for v := range out {
		switch v {
		case 2:
			s := strings.Repeat("x", v)
			fmt.Println(s)
		default:
		}
	}
	f, err := os.Open("demo.txt")
	if err != nil {
		fmt.Println(err.Error())
		return
	}
	defer f.Close()
	mux := http.NewServeMux()
	mux.HandleFunc("/", handleRoot)
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	prog, err := loader.Load(dir, "linux/amd64", loader.Options{})
	if err != nil {
		t.Fatalf("load: %v", err)
	}
	first, err := Build(prog)
	if err != nil {
		t.Fatalf("first build: %v", err)
	}
	second, err := Build(prog)
	if err != nil {
		t.Fatalf("second build: %v", err)
	}
	if first.SHA256 != second.SHA256 || first.LeanSProg != second.LeanSProg {
		t.Fatalf("frontend serialization is not deterministic")
	}
	repeatID := strconv.Itoa(loader.BoundaryID("strings", "Repeat"))
	printlnID := strconv.Itoa(loader.BoundaryID("fmt", "Println"))
	openID := strconv.Itoa(loader.BoundaryID("os", "Open"))
	closeID := strconv.Itoa(loader.BoundaryID("os", "File.Close"))
	for _, want := range []string{
		".goCall",
		".closeChan",
		".rangeLoop",
		".switchStmt",
		".extCall " + repeatID,
		".extCallStmt " + printlnID,
		".extCall " + openID,
		".deferExtCall " + closeID,
		".errMsg",
		".funcRef",
	} {
		if !strings.Contains(first.LeanSProg, want) {
			t.Fatalf("expected %q in Lean AST:\n%s", want, first.LeanSProg)
		}
	}
}

func TestBuildPreservesIllegalGoPointerEscape(t *testing.T) {
	dir := t.TempDir()
	src := `package main

func bad(p *int) {
	*p = 1
}

func main() {
	p := new(int)
	go bad(p)
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	prog, err := loader.Load(dir, "linux/amd64", loader.Options{})
	if err != nil {
		t.Fatalf("load: %v", err)
	}
	art, err := Build(prog)
	if err != nil {
		t.Fatalf("frontend build: %v", err)
	}
	if !strings.Contains(art.LeanSProg, ".goCall") {
		t.Fatalf("expected .goCall to be preserved for Lean rejection:\n%s", art.LeanSProg)
	}
}

func TestBuildV04ConstructsAndShards(t *testing.T) {
	dir := t.TempDir()
	src := `package main

import (
	"net/http"
	"sync/atomic"
)

type App struct {
	Hits *atomic.Int64
}

func (a App) handle(w http.ResponseWriter, r *http.Request) {
	a.Hits.Add(1)
	w.Header().Set("X-Path", r.URL.Path)
}

func divSafe(a, b int) int {
	if b != 0 {
		return a / b
	}
	return 0
}

func pair(x int) (int, int) {
	return x, x + 1
}

func fwd(x int) (int, int) {
	return pair(x)
}

func main() {
	xs := []int{1, 2}
	if len(xs) > 0 {
		xs[0] = divSafe(10, 2)
	}
	m := map[string]int{"a": 1}
	if len(m) > 0 {
	}
	app := App{Hits: new(atomic.Int64)}
	mux := http.NewServeMux()
	mux.HandleFunc("GET /x", app.handle)
	a, b := fwd(1)
	if a+b > 0 {
	}
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	prog, err := loader.Load(dir, "linux/amd64", loader.Options{})
	if err != nil {
		t.Fatalf("load: %v", err)
	}
	art, err := Build(prog)
	if err != nil {
		t.Fatalf("build: %v", err)
	}
	if len(art.FuncASTs) != 5 || art.BoundariesLean == "" {
		t.Fatalf("expected 5 FuncASTs and BoundariesLean, got %d / %q", len(art.FuncASTs), art.BoundariesLean)
	}
	for _, want := range []string{
		".methodCallback",
		".divVar",
		".indexZero",
		".sliceLit",
		".mapLit",
		".structLit",
		".extCallExpr",
		".retCall",
	} {
		if !strings.Contains(art.LeanSProg, want) {
			t.Fatalf("expected %q in Lean AST:\n%s", want, art.LeanSProg)
		}
	}
}
