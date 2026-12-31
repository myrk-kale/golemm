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
	"strings"
)

func worker(n int, out chan int) {
	out <- n + 1
}

func main() {
	out := make(chan int, 1)
	go worker(1, out)
	v := <-out
	s := strings.Repeat("x", v)
	fmt.Println(s)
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
	for _, want := range []string{".goCall", ".extCall " + repeatID, ".extCallStmt " + printlnID} {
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
