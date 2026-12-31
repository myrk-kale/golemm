package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func command(t *testing.T, want int, args ...string) string {
	t.Helper()
	var out, diag bytes.Buffer
	got := run(args, &out, &diag)
	if got != want || (got != 0 && (out.Len() != 0 || strings.Contains(diag.String(), "ACCEPTED"))) {
		t.Fatalf("golemm %v: exit %d, expected %d\n%s\n%s", args, got, want, out.String(), diag.String())
	}
	return out.String()
}

func TestCLI(t *testing.T) {
	command(t, 2)
	command(t, 2, "check")
	command(t, 2, "verify", "examples/pipeline")
	command(t, 2, "check", "-target", "linux/386", "examples/pipeline")
	command(t, 2, "unknown")
	command(t, 0, "help")
	command(t, 0, "version")
	dir := t.TempDir()
	command(t, 1, "check", dir)
	t.Setenv("PATH", dir)
	command(t, 2, "check", "examples/pipeline")
}

func TestCertificateRoundtrip(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	src := filepath.Join(dir, "main.go")
	pipeline, err := os.ReadFile("examples/pipeline/main.go")
	if err != nil {
		t.Fatal(err)
	}
	put := func(path string, data []byte) {
		t.Helper()
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	put(src, pipeline)
	cert := filepath.Join(dir, "report.json")
	command(t, 0, "check", "-o", cert, dir)
	command(t, 0, "verify", "-cert", cert, dir)
	content, err := os.ReadFile(cert)
	if err != nil {
		t.Fatal(err)
	}
	altered := bytes.Replace(content, []byte(".fresh"), []byte(".bogus"), 1)
	if bytes.Equal(content, altered) {
		t.Fatal("missing plan")
	}
	put(cert, altered)
	command(t, 2, "verify", "-cert", cert, dir)
	put(cert, content)
	put(src, append(pipeline, '\n'))
	command(t, 2, "verify", "-cert", cert, dir)
	put(src, pipeline)
	different := "linux/arm64"
	if runtime.GOOS == "linux" && runtime.GOARCH == "arm64" {
		different = "linux/amd64"
	}
	command(t, 2, "verify", "-target", different, "-cert", cert, dir)
	put(filepath.Join(dir, "extra.go"), []byte("package main;func other(){}"))
	command(t, 2, "verify", "-cert", cert, dir)
	put(src, []byte("package main;func main(){s:=make([]int,0);s[0]=1}"))
	command(t, 1, "verify", "-cert", cert, dir)
}

func TestStructuredReplay(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	src := `package main
 type Item struct { x int; y string }
 func alias(p *int)*int{q:=p; *q=2; return q}
 func makeItem(s []Item,i int)string{
   if 0<=i && i<len(s){s[i].x=2;return s[i].y}else{return "empty"}
 }
 func sum(s []int) int {
   n:=0
   for i:=0;i<len(s);i++ {if s[i]>0 { n=n+s[i] };s=make([]int,0)}
   return n
 }
 func main(){
   var a [2]Item
   a[1].x=4
   q:=new(int)
   p:=alias(q)
   *p=a[1].x
   v:=make([]Item,0)
   v=append(v,a[1])
   text:=makeItem(v,0)
   m:=make(map[string]int)
   m[text]=*p
 }`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	command(t, 0, "check", "-target", "linux/amd64", dir)
}

func TestReadmeExamples(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	readme, err := os.ReadFile("README.md")
	if err != nil {
		t.Fatal(err)
	}
	blocks := strings.Split(string(readme), "~~~go\n")
	if len(blocks) != 3 {
		t.Fatal("update the README acceptance cases")
	}
	for i, want := range []int{1, 0} {
		src, _, found := strings.Cut(blocks[i+1], "~~~")
		if !found {
			t.Fatal("unterminated Go example")
		}
		if i == 0 {
			src = "package main\n" + src + "\nfunc main(){}\n"
		}
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		command(t, want, "check", dir)
	}
}

func TestTrustBoundariesAndMultiPackageReplay(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	root := t.TempDir()
	extDir := filepath.Join(root, "thirdparty")
	writeFile := func(path, content string) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	writeFile(filepath.Join(extDir, "go.mod"), "module example.com/extlib\n\ngo 1.26.0\n")
	writeFile(filepath.Join(extDir, "extlib.go"), `package extlib
import "unsafe"
func Process(buf []byte) {
	if len(buf) > 0 {
		_ = unsafe.Sizeof(buf[0])
		buf[0] = 42
	}
}
func Label(n int) string {
	if n > 0 {
		return "pos"
	}
	return "zero"
}
`)

	appDir := filepath.Join(root, "app")
	writeFile(filepath.Join(appDir, "go.mod"), "module example.com/myapp\n\ngo 1.26.0\n\nrequire example.com/extlib v0.0.0\n\nreplace example.com/extlib => ../thirdparty\n")
	writeFile(filepath.Join(appDir, "calc", "calc.go"), `package calc

type Summary struct {
	Total int
}

func Sum(xs []int) Summary {
	acc := 0
	for i := 0; i < len(xs); i++ {
		acc += xs[i]
	}
	return Summary{Total: acc}
}
`)
	writeFile(filepath.Join(appDir, "main.go"), `package main

import (
	"fmt"

	"example.com/extlib"
	"example.com/myapp/calc"
)

func main() {
	xs := make([]int, 0, 4)
	xs = append(xs, 10, 20)
	res := calc.Sum(xs)
	tag := extlib.Label(res.Total)
	buf := make([]byte, 4)
	extlib.Process(buf)
	fmt.Println(tag, res.Total)
}
`)

	// Without a borrow contract for extlib.Process(buf), golemm must fail closed (exit 1).
	command(t, 1, "check", appDir)

	boundaryPath := filepath.Join(appDir, "golemm.boundaries.json")
	writeFile(boundaryPath, `{
  "contracts": [
    {"package": "example.com/extlib", "symbol": "Process", "args": ["borrow"], "return": "none"}
  ]
}
`)
	certPath := filepath.Join(root, "app.json")
	command(t, 0, "check", "-o", certPath, appDir)
	command(t, 0, "verify", "-cert", certPath, appDir)

	raw, err := os.ReadFile(certPath)
	if err != nil {
		t.Fatal(err)
	}
	var parsed struct {
		FrontendSHA256     string
		BoundaryFileSHA256 string
		Sources            []struct{ Name string }
		Dependencies       []struct{ ImportPath string }
		Boundaries         []struct {
			Package string
			Symbol  string
		}
		ExternalCalls []struct {
			Package string
			Symbol  string
		}
	}
	if err := json.Unmarshal(raw, &parsed); err != nil {
		t.Fatal(err)
	}
	if parsed.FrontendSHA256 == "" || parsed.BoundaryFileSHA256 == "" {
		t.Fatalf("missing frontend or boundary digest in certificate")
	}
	if len(parsed.Sources) != 2 {
		t.Fatalf("expected 2 verified application sources (main + calc), got %+v", parsed.Sources)
	}
	if len(parsed.Dependencies) != 2 {
		t.Fatalf("expected 2 trusted external deps (extlib + fmt), got %+v", parsed.Dependencies)
	}
	if len(parsed.ExternalCalls) != 3 {
		t.Fatalf("expected 3 external boundary calls, got %+v", parsed.ExternalCalls)
	}

	// Mutating the boundary contract file must invalidate verification.
	writeFile(boundaryPath, `{"contracts": [{"package": "example.com/extlib", "symbol": "Process", "args": ["borrow"], "return": "none"}]}`)
	command(t, 2, "verify", "-cert", certPath, appDir)

	// Introducing an S15 bug inside the internal package `calc` MUST be caught.
	writeFile(filepath.Join(appDir, "calc", "calc.go"), `package calc

type Summary struct {
	Total int
}

func Sum(xs []int) Summary {
	return Summary{Total: xs[0]}
}
`)
	command(t, 1, "check", appDir)
}

func TestProductionHTTPAPI(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	src := `package main

import (
	"encoding/json"
	"log/slog"
	"net/http"
	"os"
)

type HealthResp struct {
	Status string ` + "`json:\"status\"`" + `
	Code   int    ` + "`json:\"code\"`" + `
}

type EchoReq struct {
	Message string ` + "`json:\"message\"`" + `
}

func handleHealth(w http.ResponseWriter, r *http.Request) {
	payload := HealthResp{Status: "ok", Code: http.StatusOK}
	body, err := json.Marshal(payload)
	if err != nil {
		http.Error(w, err.Error(), http.StatusInternalServerError)
		return
	}
	hdr := w.Header()
	hdr.Set("Content-Type", "application/json")
	w.WriteHeader(http.StatusOK)
	_, writeErr := w.Write(body)
	if writeErr != nil {
		slog.Error("write failed", "err", writeErr.Error())
	}
}

func loadConfig(path string) (EchoReq, error) {
	var cfg EchoReq
	f, err := os.Open(path)
	if err != nil {
		return cfg, err
	}
	defer f.Close()
	raw, readErr := os.ReadFile(path)
	if readErr != nil {
		return cfg, readErr
	}
	out := new(EchoReq)
	if uErr := json.Unmarshal(raw, out); uErr != nil {
		return cfg, uErr
	}
	return *out, nil
}

func main() {
	cfg, err := loadConfig("config.json")
	if err != nil {
		slog.Warn("using default config", "err", err.Error())
	} else {
		slog.Info("loaded config", "msg", cfg.Message)
	}
	mux := http.NewServeMux()
	mux.HandleFunc("GET /health", handleHealth)
	if listenErr := http.ListenAndServe(":8080", mux); listenErr != nil {
		slog.Error("server exited", "err", listenErr.Error())
	}
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	cert := filepath.Join(dir, "api.json")
	command(t, 0, "check", "-o", cert, dir)
	command(t, 0, "verify", "-cert", cert, dir)

	// Negative test: defer f.Close() BEFORE checking err != nil must be rejected.
	badDir := t.TempDir()
	badSrc := `package main

import "os"

func main() {
	f, err := os.Open("config.json")
	defer f.Close()
	if err != nil {
		return
	}
}
`
	if err := os.WriteFile(filepath.Join(badDir, "main.go"), []byte(badSrc), 0600); err != nil {
		t.Fatal(err)
	}
	command(t, 1, "check", badDir)
}

func TestProductionCLIAndAlgorithms(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	src := `package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"flag"
	"fmt"
	"sort"
	"strconv"
	"strings"
)

type MetricID int64

const (
	ModeSum = iota
	ModeAvg
)

type Stats struct {
	ID    MetricID
	Count int
	Total float64
}

func (s *Stats) Add(v float64) {
	s.Count++
	s.Total += v
}

func (s Stats) Mean() float64 {
	if s.Count == 0 {
		return 0.0
	}
	return s.Total / float64(s.Count)
}

func hashText(input string) string {
	raw := []byte(input)
	digest := sha256.Sum256(raw)
	buf := make([]byte, 0, 32)
	for _, b := range digest {
		buf = append(buf, b)
	}
	res := hex.EncodeToString(buf)
	return res
}

func main() {
	csvFlag := flag.String("vals", "10,3,7,2", "comma-separated ints")
	modeFlag := flag.Int("mode", ModeSum, "0=sum, 1=avg")
	flag.Parse()

	parts := strings.Split(*csvFlag, ",")
	nums := make([]int, 0, 16)
	seen := make(map[int]int)
	st := new(Stats)
	st.ID = MetricID(1)

	for _, part := range parts {
		n, err := strconv.Atoi(part)
		if err != nil {
			fmt.Println("skip:", err.Error())
			continue
		}
		nums = append(nums, n)
		seen[n] += 1
		st.Add(float64(n))
	}
	sort.Ints(nums)

	copied := make([]int, uint(len(nums)))
	nCopied := copy(copied, nums)
	idx := 0
	if nCopied > 0 {
		if 0 <= idx && idx < len(copied) {
			lo := min(copied[idx], 0)
			hi := max(lo, 1<<3)
			delete(seen, hi)
		}
	}

	out := bytes.NewBufferString("hash=")
	digestStr := hashText(*csvFlag)
	_, _ = out.WriteString(digestStr)
	summary := out.String()
	snap := *st
	switch *modeFlag {
	case ModeAvg:
		meanVal := snap.Mean()
		fmt.Println(summary, meanVal)
	default:
		fmt.Println(summary, snap.Total)
	}
	clear(seen)
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	cert := filepath.Join(dir, "cli.json")
	command(t, 0, "check", "-o", cert, dir)
	command(t, 0, "verify", "-cert", cert, dir)
}

func TestProductionHighConcurrency(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	src := `package main

import (
	"context"
	"errors"
	"fmt"
	"time"
)

type Job struct {
	ID    int
	Value int
}

type Result struct {
	ID     int
	Output int
	Err    error
}

func worker(ctx context.Context, id int, jobs <-chan Job, results chan<- Result) {
	for job := range jobs {
		if ctxErr := ctx.Err(); ctxErr != nil {
			results <- Result{ID: job.ID, Err: ctxErr}
			return
		}
		if job.Value < 0 {
			negErr := errors.New("negative input")
			results <- Result{ID: job.ID, Err: negErr}
			continue
		}
		results <- Result{ID: job.ID, Output: job.Value * 2}
	}
}

func main() {
	ctx := context.Background()
	jobs := make(chan Job, 8)
	results := make(chan Result, 8)

	for w := range 4 {
		go worker(ctx, w, jobs, results)
	}
	for i := range 6 {
		jobs <- Job{ID: i, Value: i - 1}
	}
	close(jobs)

	timeout := time.After(time.Second)
	done := 0
	for done < 6 {
		select {
		case res := <-results:
			done++
			resErr := res.Err
			if resErr != nil {
				fmt.Println("job failed", res.ID, resErr.Error())
			} else {
				fmt.Println("job ok", res.ID, res.Output)
			}
		case <-timeout:
			fmt.Println("timed out")
			done = 6
		}
	}
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	cert := filepath.Join(dir, "pool.json")
	command(t, 0, "check", "-o", cert, dir)
	command(t, 0, "verify", "-cert", cert, dir)

	// Negative test: sending a mutable slice across a goroutine boundary MUST still be rejected (S14).
	badDir := t.TempDir()
	badSrc := `package main

func badWorker(buf []int) {
	if len(buf) > 0 {
		buf[0] = 1
	}
}

func main() {
	s := make([]int, 4)
	go badWorker(s)
}
`
	if err := os.WriteFile(filepath.Join(badDir, "main.go"), []byte(badSrc), 0600); err != nil {
		t.Fatal(err)
	}
	command(t, 1, "check", badDir)
}
