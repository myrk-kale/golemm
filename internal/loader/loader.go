// Package loader snapshots Go application packages, resolves trusted external
// dependencies via export data, and loads optional boundary contract files.
package loader

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
)

const DefaultBoundaryFile = "golemm.boundaries.json"

type Diagnostic struct {
	Position string
	Rule     string
	Reason   string
}

func (d Diagnostic) Error() string { return fmt.Sprintf("%s: %s: %s", d.Position, d.Rule, d.Reason) }

type Source struct {
	Name   string
	SHA256 string
}

type Dependency struct {
	ImportPath string
	Module     string `json:",omitempty"`
	Version    string `json:",omitempty"`
	Standard   bool
}

type ArgMode string

const (
	ArgData     ArgMode = "data"
	ArgRead     ArgMode = "read"
	ArgBorrow   ArgMode = "borrow"
	ArgMove     ArgMode = "move"
	ArgChannel  ArgMode = "channel"
	ArgShared   ArgMode = "shared"
	ArgCallback ArgMode = "callback"
)

type RetMode string

const (
	RetNone            RetMode = "none"
	RetData            RetMode = "data"
	RetError           RetMode = "error"
	RetFreshHandle     RetMode = "fresh_handle"
	RetFreshChannel    RetMode = "fresh_channel"
	RetFreshShared     RetMode = "fresh_shared"
	RetFallibleHandle  RetMode = "fallible_handle"
	RetFallibleChannel RetMode = "fallible_channel"
	RetFallibleShared  RetMode = "fallible_shared"
)

type Boundary struct {
	ID         int
	Package    string
	Symbol     string
	Args       []ArgMode
	Variadic   bool      `json:",omitempty"`
	Returns    []RetMode `json:",omitempty"`
	AllowSpawn bool      `json:",omitempty"`
	Source     string    `json:",omitempty"`
}

func (b Boundary) FalliblePair() (int, int, bool) {
	handleIdx := -1
	errIdx := -1
	for i, r := range b.Returns {
		switch r {
		case RetFallibleHandle, RetFallibleChannel, RetFallibleShared:
			handleIdx = i
		case RetError:
			errIdx = i
		}
	}
	if handleIdx >= 0 && errIdx >= 0 {
		return handleIdx, errIdx, true
	}
	return -1, -1, false
}

type Options struct {
	BoundaryFile         string
	DepCerts             []string
	ExpectedProfile      string
	ExpectedLeanVersion  string
	ExpectedTheorySHA256 string
}

type Package struct {
	ImportPath string
	Dir        string
	Name       string
	Files      []*ast.File
	Types      *types.Package
	Info       *types.Info
	Root       bool
}

type Program struct {
	Target             string
	Toolchain          string
	PackagePath        string
	FileSet            *token.FileSet
	Sizes              types.Sizes
	Sources            []Source
	Packages           []*Package
	InternalByPkg      map[*types.Package]*Package
	Dependencies       []Dependency
	VerifiedDeps       []VerifiedDep
	ExplicitBoundaries map[BoundaryKey]Boundary
	OpaqueTypes        map[OpaqueKey]OpaqueType
	OpaqueFields       map[OpaqueFieldKey]OpaqueField
	ReadOnlyGlobals    map[BoundaryKey]Boundary
	OpaqueConstructors map[OpaqueKey]OpaqueConstructor
	BoundaryFileSHA256 string
}

type BoundaryKey struct {
	Package string
	Symbol  string
}

func BoundaryID(pkgPath, symbol string) int {
	h := sha256.Sum256([]byte(pkgPath + "\x00" + symbol))
	v := binary.BigEndian.Uint32(h[:4])
	if v == 0 {
		v = 1
	}
	return int(v)
}

var (
	fileName       = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*\.go$`)
	identifier     = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	toolchain      = regexp.MustCompile(`^go1\.26(\.[0-9]+)?$`)
	platformSuffix = map[string]bool{
		"aix": true, "android": true, "darwin": true, "dragonfly": true, "freebsd": true,
		"hurd": true, "illumos": true, "ios": true, "js": true, "linux": true, "netbsd": true,
		"openbsd": true, "plan9": true, "solaris": true, "unix": true, "wasip1": true, "windows": true,
		"386": true, "amd64": true, "arm": true, "arm64": true, "loong64": true, "mips": true,
		"mips64": true, "mips64le": true, "mipsle": true, "ppc64": true, "ppc64le": true,
		"riscv64": true, "s390x": true, "wasm": true,
	}
)

func hasPlatformSuffix(name string) bool {
	base := strings.TrimSuffix(name, ".go")
	parts := strings.Split(base, "_")
	if len(parts) < 2 {
		return false
	}
	return platformSuffix[parts[len(parts)-1]]
}

type opaqueSpecJSON struct {
	Package        string     `json:"package"`
	Name           string     `json:"type"`
	Pointer        bool       `json:"pointer,omitempty"`
	Mode           OpaqueMode `json:"mode"`
	Allocatable    bool       `json:"allocatable,omitempty"`
	ReviewRequired bool       `json:"review_required,omitempty"`
}

type opaqueFieldSpecJSON struct {
	Package        string  `json:"package"`
	TypeName       string  `json:"type"`
	Field          string  `json:"field"`
	ReceiverMode   ArgMode `json:"receiver_mode"`
	Return         RetMode `json:"return"`
	ReviewRequired bool    `json:"review_required,omitempty"`
}

type opaqueConstructorFieldJSON struct {
	Name string  `json:"name"`
	Mode ArgMode `json:"mode"`
}

type opaqueConstructorSpecJSON struct {
	Package        string                       `json:"package"`
	TypeName       string                       `json:"type"`
	Required       []string                     `json:"required,omitempty"`
	Fields         []opaqueConstructorFieldJSON `json:"fields,omitempty"`
	Return         RetMode                      `json:"return,omitempty"`
	ReviewRequired bool                         `json:"review_required,omitempty"`
}

type boundaryFileJSON struct {
	OpaqueTypes        []opaqueSpecJSON            `json:"opaque_types,omitempty"`
	OpaqueFields       []opaqueFieldSpecJSON       `json:"opaque_fields,omitempty"`
	OpaqueConstructors []opaqueConstructorSpecJSON `json:"opaque_constructors,omitempty"`
	Contracts          []boundarySpecJSON          `json:"contracts,omitempty"`
}

type boundarySpecJSON struct {
	Package        string    `json:"package"`
	Symbol         string    `json:"symbol"`
	Args           []ArgMode `json:"args,omitempty"`
	Variadic       bool      `json:"variadic,omitempty"`
	Return         RetMode   `json:"return,omitempty"`
	Returns        []RetMode `json:"returns,omitempty"`
	AllowSpawn     bool      `json:"allow_spawn,omitempty"`
	ReviewRequired bool      `json:"review_required,omitempty"`
}

func loadBoundaries(dir, explicit string) (
	map[BoundaryKey]Boundary,
	map[OpaqueKey]OpaqueType,
	map[OpaqueFieldKey]OpaqueField,
	map[OpaqueKey]OpaqueConstructor,
	string,
	error,
) {
	boundaries := StdlibBoundaries()
	opaques := StdlibOpaqueTypes()
	opaqueFields := StdlibOpaqueFields()
	opaqueCtors := StdlibOpaqueConstructors()
	path := explicit
	if path == "" {
		candidate := filepath.Join(dir, DefaultBoundaryFile)
		info, err := os.Lstat(candidate)
		if err != nil {
			if os.IsNotExist(err) {
				return boundaries, opaques, opaqueFields, opaqueCtors, "", nil
			}
			return nil, nil, nil, nil, "", err
		}
		if info.Mode()&os.ModeSymlink != 0 || !info.Mode().IsRegular() {
			return nil, nil, nil, nil, "", Diagnostic{DefaultBoundaryFile, "S20", "boundary file must be a regular file without symlinks"}
		}
		path = candidate
	} else {
		info, err := os.Lstat(path)
		if err != nil {
			return nil, nil, nil, nil, "", err
		}
		if info.Mode()&os.ModeSymlink != 0 || !info.Mode().IsRegular() {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "boundary file must be a regular file without symlinks"}
		}
	}
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, nil, nil, nil, "", err
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	var cfg boundaryFileJSON
	if err := dec.Decode(&cfg); err != nil {
		return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid boundary contract file: %v", err)}
	}
	if err := dec.Decode(&struct{}{}); !errors.Is(err, io.EOF) {
		return nil, nil, nil, nil, "", Diagnostic{path, "S20", "unexpected trailing data in boundary contract file"}
	}
	seenOpaques := make(map[OpaqueKey]bool, len(cfg.OpaqueTypes))
	for _, spec := range cfg.OpaqueTypes {
		if spec.ReviewRequired {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("opaque type %s.%s has review_required: true; audit and remove review_required before verification", spec.Package, spec.Name)}
		}
		if spec.Package == "" || spec.Name == "" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "opaque type requires non-empty package and type"}
		}
		if spec.Package == "unsafe" || spec.Package == "C" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S02", "unsafe and C types cannot be contracted"}
		}
		switch spec.Mode {
		case OpaqueValue, OpaqueConfined, OpaqueShared:
		default:
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid opaque type mode %q", spec.Mode)}
		}
		key := OpaqueKey{Package: spec.Package, Name: spec.Name, Pointer: spec.Pointer}
		if seenOpaques[key] {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("duplicate opaque type %s.%s", spec.Package, spec.Name)}
		}
		seenOpaques[key] = true
		opaques[key] = OpaqueType{
			Package:     spec.Package,
			Name:        spec.Name,
			Pointer:     spec.Pointer,
			Mode:        spec.Mode,
			Allocatable: spec.Allocatable,
			Source:      "manifest",
		}
	}
	seenFields := make(map[OpaqueFieldKey]bool, len(cfg.OpaqueFields))
	for _, spec := range cfg.OpaqueFields {
		if spec.ReviewRequired {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("opaque field %s.%s.%s has review_required: true; audit and remove review_required before verification", spec.Package, spec.TypeName, spec.Field)}
		}
		if spec.Package == "" || spec.TypeName == "" || spec.Field == "" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "opaque field requires non-empty package, type, and field"}
		}
		if spec.Package == "unsafe" || spec.Package == "C" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S02", "unsafe and C fields cannot be contracted"}
		}
		switch spec.ReceiverMode {
		case ArgData, ArgBorrow, ArgShared:
		default:
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid opaque field receiver_mode %q", spec.ReceiverMode)}
		}
		switch spec.Return {
		case RetData, RetError, RetFreshHandle, RetFreshChannel, RetFreshShared:
		default:
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid opaque field return mode %q", spec.Return)}
		}
		fkey := OpaqueFieldKey{Package: spec.Package, TypeName: spec.TypeName, Field: spec.Field}
		if seenFields[fkey] {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("duplicate opaque field %s.%s.%s", spec.Package, spec.TypeName, spec.Field)}
		}
		seenFields[fkey] = true
		sym := spec.TypeName + "." + spec.Field
		opaqueFields[fkey] = OpaqueField{
			Package:  spec.Package,
			TypeName: spec.TypeName,
			Field:    spec.Field,
			Boundary: Boundary{
				ID:      BoundaryID(spec.Package, sym),
				Package: spec.Package,
				Symbol:  sym,
				Args:    []ArgMode{spec.ReceiverMode},
				Returns: []RetMode{spec.Return},
				Source:  "manifest",
			},
		}
	}
	seenCtors := make(map[OpaqueKey]bool, len(cfg.OpaqueConstructors))
	for _, spec := range cfg.OpaqueConstructors {
		if spec.ReviewRequired {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("opaque constructor %s.%s has review_required: true; audit and remove review_required before verification", spec.Package, spec.TypeName)}
		}
		if spec.Package == "" || spec.TypeName == "" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "opaque constructor requires non-empty package and type"}
		}
		if spec.Package == "unsafe" || spec.Package == "C" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S02", "unsafe and C constructors cannot be contracted"}
		}
		ret := spec.Return
		if ret == "" {
			ret = RetFreshHandle
		}
		switch ret {
		case RetFreshHandle, RetFreshShared:
		default:
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid opaque constructor return mode %q", ret)}
		}
		fields := make([]ConstructorField, 0, len(spec.Fields))
		args := make([]ArgMode, 0, len(spec.Fields))
		for _, f := range spec.Fields {
			if f.Name == "" {
				return nil, nil, nil, nil, "", Diagnostic{path, "S20", "opaque constructor field requires non-empty name"}
			}
			switch f.Mode {
			case ArgData, ArgRead, ArgBorrow, ArgMove, ArgChannel, ArgShared, ArgCallback:
			default:
				return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid opaque constructor field mode %q", f.Mode)}
			}
			fields = append(fields, ConstructorField{Name: f.Name, Mode: f.Mode})
			args = append(args, f.Mode)
		}
		ckey := OpaqueKey{Package: spec.Package, Name: spec.TypeName, Pointer: true}
		if seenCtors[ckey] {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("duplicate opaque constructor %s.%s", spec.Package, spec.TypeName)}
		}
		seenCtors[ckey] = true
		sym := spec.TypeName + ".New"
		opaqueCtors[ckey] = OpaqueConstructor{
			Package:  spec.Package,
			TypeName: spec.TypeName,
			Required: append([]string(nil), spec.Required...),
			Fields:   fields,
			Boundary: Boundary{
				ID:      BoundaryID(spec.Package, sym),
				Package: spec.Package,
				Symbol:  sym,
				Args:    args,
				Returns: []RetMode{ret},
				Source:  "manifest",
			},
		}
	}
	seenContracts := make(map[BoundaryKey]bool, len(cfg.Contracts))
	for _, spec := range cfg.Contracts {
		if spec.ReviewRequired {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("boundary contract %s.%s has review_required: true; audit and remove review_required before verification", spec.Package, spec.Symbol)}
		}
		if spec.Package == "" || spec.Symbol == "" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "boundary contract requires non-empty package and symbol"}
		}
		if spec.Package == "unsafe" || spec.Package == "C" {
			return nil, nil, nil, nil, "", Diagnostic{path, "S02", "unsafe and C packages cannot be contracted"}
		}
		if spec.Variadic && len(spec.Args) == 0 {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "variadic boundary contract requires at least one argument mode"}
		}
		for _, m := range spec.Args {
			switch m {
			case ArgData, ArgChannel, ArgShared, ArgCallback:
			case ArgRead, ArgBorrow, ArgMove:
				if spec.AllowSpawn {
					return nil, nil, nil, nil, "", Diagnostic{path, "S20", "allow_spawn cannot be combined with read, borrow, or move handle arguments"}
				}
			default:
				return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid argument boundary mode %q", m)}
			}
		}
		if spec.Return != "" && len(spec.Returns) > 0 {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "specify either return or returns, not both"}
		}
		var rets []RetMode
		if len(spec.Returns) > 0 {
			rets = append([]RetMode(nil), spec.Returns...)
		} else if spec.Return != "" && spec.Return != RetNone {
			rets = []RetMode{spec.Return}
		}
		fallibles := 0
		hasErr := false
		for _, r := range rets {
			switch r {
			case RetData, RetFreshHandle, RetFreshChannel, RetFreshShared:
			case RetError:
				hasErr = true
			case RetFallibleHandle, RetFallibleChannel, RetFallibleShared:
				fallibles++
			default:
				return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("invalid return boundary mode %q", r)}
			}
		}
		if fallibles > 1 || (fallibles == 1 && !hasErr) {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", "fallible return requires exactly one fallible handle paired with an error return"}
		}
		key := BoundaryKey{Package: spec.Package, Symbol: spec.Symbol}
		if seenContracts[key] {
			return nil, nil, nil, nil, "", Diagnostic{path, "S20", fmt.Sprintf("duplicate boundary contract for %s.%s", spec.Package, spec.Symbol)}
		}
		seenContracts[key] = true
		boundaries[key] = Boundary{
			ID:         BoundaryID(spec.Package, spec.Symbol),
			Package:    spec.Package,
			Symbol:     spec.Symbol,
			Args:       append([]ArgMode(nil), spec.Args...),
			Variadic:   spec.Variadic,
			Returns:    rets,
			AllowSpawn: spec.AllowSpawn,
			Source:     "manifest",
		}
	}
	return boundaries, opaques, opaqueFields, opaqueCtors, fmt.Sprintf("%x", sha256.Sum256(raw)), nil
}

type listModule struct {
	Path    string `json:"Path"`
	Version string `json:"Version"`
	Main    bool   `json:"Main"`
	Dir     string `json:"Dir"`
}

type listPkg struct {
	Dir        string      `json:"Dir"`
	ImportPath string      `json:"ImportPath"`
	Name       string      `json:"Name"`
	Export     string      `json:"Export"`
	Standard   bool        `json:"Standard"`
	Imports    []string    `json:"Imports"`
	Module     *listModule `json:"Module"`
	Error      *struct {
		Err string `json:"Err"`
	} `json:"Error"`
}

func resolveGoList(dir, target string, imports []string) (map[string]listPkg, error) {
	goos, goarch, _ := strings.Cut(target, "/")
	args := append([]string{"list", "-export", "-json", "-deps"}, imports...)
	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	env := make([]string, 0, len(os.Environ())+5)
	for _, kv := range os.Environ() {
		if strings.HasPrefix(kv, "GOOS=") || strings.HasPrefix(kv, "GOARCH=") ||
			strings.HasPrefix(kv, "CGO_ENABLED=") || strings.HasPrefix(kv, "GOFLAGS=") ||
			strings.HasPrefix(kv, "GOWORK=") {
			continue
		}
		env = append(env, kv)
	}
	env = append(env, "GOOS="+goos, "GOARCH="+goarch, "CGO_ENABLED=0", "GOFLAGS=", "GOWORK=off")
	cmd.Env = env
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		msg := strings.TrimSpace(stderr.String())
		if msg == "" {
			msg = err.Error()
		}
		return nil, Diagnostic{dir, "S03", "failed to resolve imports: " + msg}
	}
	pkgs := make(map[string]listPkg)
	dec := json.NewDecoder(&stdout)
	for {
		var p listPkg
		if err := dec.Decode(&p); err != nil {
			if errors.Is(err, io.EOF) {
				break
			}
			return nil, fmt.Errorf("decode go list output: %w", err)
		}
		if p.Error != nil && p.Error.Err != "" {
			return nil, Diagnostic{dir, "S03", p.Error.Err}
		}
		pkgs[p.ImportPath] = p
	}
	return pkgs, nil
}

func readDirFiles(fs *token.FileSet, dir, prefix string) ([]*ast.File, []Source, []string, string, error) {
	root, err := os.Lstat(dir)
	if err != nil {
		return nil, nil, nil, "", err
	}
	if !root.IsDir() {
		return nil, nil, nil, "", Diagnostic{dir, "S02", "expected a directory without symlink indirection"}
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, nil, nil, "", err
	}
	var (
		files   []*ast.File
		sources []Source
		pkgName string
		impSet  = make(map[string]bool)
	)
	for _, e := range entries {
		name := e.Name()
		if e.Type()&os.ModeSymlink != 0 {
			return nil, nil, nil, "", Diagnostic{name, "S02", "symbolic link in package"}
		}
		if e.IsDir() {
			continue
		}
		switch strings.ToLower(filepath.Ext(name)) {
		case ".go":
		case ".s", ".sx", ".o", ".a", ".syso", ".c", ".cc", ".cxx", ".cpp", ".h", ".hpp", ".hh", ".hxx", ".f", ".for", ".f90", ".m", ".swig", ".swigcxx":
			return nil, nil, nil, "", Diagnostic{name, "S02", "foreign code or object file"}
		default:
			continue
		}
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		if !fileName.MatchString(name) || hasPlatformSuffix(name) || !e.Type().IsRegular() {
			return nil, nil, nil, "", Diagnostic{name, "S02", "expected a regular source without platform suffixes"}
		}
		path := filepath.Join(dir, name)
		info, err := os.Lstat(path)
		if err != nil {
			return nil, nil, nil, "", err
		}
		if !info.Mode().IsRegular() {
			return nil, nil, nil, "", Diagnostic{name, "S02", "source is not regular"}
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return nil, nil, nil, "", err
		}
		displayName := name
		if prefix != "" {
			displayName = prefix + "/" + name
		}
		sources = append(sources, Source{Name: displayName, SHA256: fmt.Sprintf("%x", sha256.Sum256(data))})
		f, err := parser.ParseFile(fs, displayName, data, parser.ParseComments|parser.SkipObjectResolution|parser.AllErrors)
		if err != nil {
			return nil, nil, nil, "", Diagnostic{displayName, "S03", err.Error()}
		}
		if !identifier.MatchString(f.Name.Name) {
			return nil, nil, nil, "", Diagnostic{fs.PositionFor(f.Name.Pos(), false).String(), "S02", "invalid package name"}
		}
		if pkgName == "" {
			pkgName = f.Name.Name
		} else if f.Name.Name != pkgName {
			return nil, nil, nil, "", Diagnostic{fs.PositionFor(f.Name.Pos(), false).String(), "S02", "multiple package names in directory"}
		}
		for _, spec := range f.Imports {
			if spec.Name != nil {
				alias := spec.Name.Name
				if alias == "_" || alias == "." {
					return nil, nil, nil, "", Diagnostic{fs.PositionFor(spec.Pos(), false).String(), "S02", "blank and dot imports are forbidden"}
				}
				if !identifier.MatchString(alias) {
					return nil, nil, nil, "", Diagnostic{fs.PositionFor(spec.Pos(), false).String(), "S04", "invalid import alias"}
				}
			}
			impPath, err := strconv.Unquote(spec.Path.Value)
			if err != nil || impPath == "" {
				return nil, nil, nil, "", Diagnostic{fs.PositionFor(spec.Pos(), false).String(), "S02", "invalid import path"}
			}
			if impPath == "unsafe" || impPath == "C" || strings.HasPrefix(impPath, "runtime/cgo") {
				return nil, nil, nil, "", Diagnostic{fs.PositionFor(spec.Pos(), false).String(), "S02", "unsafe and C imports are forbidden"}
			}
			impSet[impPath] = true
		}
		for _, group := range f.Comments {
			for _, cm := range group.List {
				s := cm.Text
				if s != "//" && (!strings.HasPrefix(s, "// ") || strings.HasPrefix(strings.TrimSpace(s[2:]), "+build") || strings.HasSuffix(strings.TrimSpace(s), "\\")) {
					return nil, nil, nil, "", Diagnostic{fs.PositionFor(cm.Pos(), false).String(), "S02", "only ordinary // comments with a space are allowed"}
				}
			}
		}
		files = append(files, f)
	}
	if len(files) == 0 {
		return nil, nil, nil, "", Diagnostic{dir, "S02", "no Go sources"}
	}
	imports := make([]string, 0, len(impSet))
	for imp := range impSet {
		imports = append(imports, imp)
	}
	sort.Strings(imports)
	return files, sources, imports, pkgName, nil
}

type hybridImporter struct {
	internal map[string]*types.Package
	external types.Importer
}

func (h *hybridImporter) Import(path string) (*types.Package, error) {
	if p, ok := h.internal[path]; ok {
		return p, nil
	}
	if h.external == nil {
		return nil, fmt.Errorf("missing importer for %q", path)
	}
	return h.external.Import(path)
}

func Load(dir, target string, opts Options) (*Program, error) {
	if !toolchain.MatchString(runtime.Version()) {
		return nil, fmt.Errorf("S01: build golemm with Go 1.26.x (got %s)", runtime.Version())
	}
	switch target {
	case "linux/amd64", "linux/arm64", "darwin/arm64":
	default:
		return nil, fmt.Errorf("S01: unsupported target %q", target)
	}
	_, arch, _ := strings.Cut(target, "/")
	sizes := types.SizesFor("gc", arch)

	explicit, opaques, opaqueFields, opaqueCtors, boundarySHA, err := loadBoundaries(dir, opts.BoundaryFile)
	if err != nil {
		return nil, err
	}

	fs := token.NewFileSet()
	rootFiles, rootSources, rootImports, rootPkgName, err := readDirFiles(fs, dir, "")
	if err != nil {
		return nil, err
	}

	prog := &Program{
		Target:             target,
		Toolchain:          runtime.Version(),
		PackagePath:        detectModuleImportPath(dir),
		FileSet:            fs,
		Sizes:              sizes,
		InternalByPkg:      make(map[*types.Package]*Package),
		ExplicitBoundaries: explicit,
		OpaqueTypes:        opaques,
		OpaqueFields:       opaqueFields,
		ReadOnlyGlobals:    StdlibReadOnlyGlobals(),
		OpaqueConstructors: opaqueCtors,
		BoundaryFileSHA256: boundarySHA,
	}

	// Fast path: closed package with no imports.
	if len(rootImports) == 0 {
		if _, err := loadVerifiedDepCerts(nil, nil, opts, prog.ExplicitBoundaries, prog.OpaqueTypes, prog.OpaqueFields); err != nil {
			return nil, err
		}
		info := newTypesInfo()
		cfg := types.Config{GoVersion: "go1.26", Sizes: sizes}
		pkg, err := cfg.Check(rootPkgName, fs, rootFiles, info)
		if err != nil {
			return nil, Diagnostic{dir, "S03", err.Error()}
		}
		if rootPkgName == "main" {
			if _, ok := pkg.Scope().Lookup("main").(*types.Func); !ok {
				return nil, Diagnostic{dir, "S02", "missing func main()"}
			}
		}
		p := &Package{
			ImportPath: rootPkgName,
			Dir:        dir,
			Name:       rootPkgName,
			Files:      rootFiles,
			Types:      pkg,
			Info:       info,
			Root:       true,
		}
		prog.Sources = rootSources
		prog.Packages = []*Package{p}
		prog.InternalByPkg[pkg] = p
		return prog, nil
	}

	listed, err := resolveGoList(dir, target, rootImports)
	if err != nil {
		return nil, err
	}

	// Separate internal application packages (same main module) from external trusted deps.
	isInternal := func(imp string) (listPkg, bool) {
		p, ok := listed[imp]
		if !ok || p.Standard || p.Module == nil || !p.Module.Main || p.Dir == "" {
			return listPkg{}, false
		}
		return p, true
	}

	// Collect all internal packages in deterministic topological order (dependencies first).
	var (
		order    []string
		visiting = make(map[string]bool)
		visited  = make(map[string]bool)
		extUsed  = make(map[string]bool)
		rawFiles = make(map[string][]*ast.File)
		rawSrcs  = make(map[string][]Source)
		rawNames = make(map[string]string)
	)
	var visit func(imp string) error
	visit = func(imp string) error {
		lp, ok := isInternal(imp)
		if !ok {
			extUsed[imp] = true
			return nil
		}
		if visited[imp] {
			return nil
		}
		if visiting[imp] {
			return Diagnostic{dir, "S03", "cyclic internal import: " + imp}
		}
		visiting[imp] = true
		files, srcs, imps, name, err := readDirFiles(fs, lp.Dir, imp)
		if err != nil {
			return err
		}
		rawFiles[imp] = files
		rawSrcs[imp] = srcs
		rawNames[imp] = name
		for _, child := range imps {
			if err := visit(child); err != nil {
				return err
			}
		}
		visiting[imp] = false
		visited[imp] = true
		order = append(order, imp)
		return nil
	}
	for _, imp := range rootImports {
		if err := visit(imp); err != nil {
			return nil, err
		}
	}

	lookup := func(path string) (io.ReadCloser, error) {
		p, ok := listed[path]
		if !ok || p.Export == "" {
			return nil, fmt.Errorf("missing export data for package %q", path)
		}
		return os.Open(p.Export)
	}
	extImporter := importer.ForCompiler(fs, "gc", lookup)
	checkedInternal := make(map[string]*types.Package, len(order))
	imp := &hybridImporter{internal: checkedInternal, external: extImporter}

	for _, impPath := range order {
		info := newTypesInfo()
		cfg := types.Config{GoVersion: "go1.26", Sizes: sizes, Importer: imp}
		tpkg, err := cfg.Check(impPath, fs, rawFiles[impPath], info)
		if err != nil {
			return nil, Diagnostic{impPath, "S03", err.Error()}
		}
		checkedInternal[impPath] = tpkg
		p := &Package{
			ImportPath: impPath,
			Dir:        listed[impPath].Dir,
			Name:       rawNames[impPath],
			Files:      rawFiles[impPath],
			Types:      tpkg,
			Info:       info,
			Root:       false,
		}
		prog.Sources = append(prog.Sources, rawSrcs[impPath]...)
		prog.Packages = append(prog.Packages, p)
		prog.InternalByPkg[tpkg] = p
	}

	// Type-check root package last against all checked internal and external packages.
	rootInfo := newTypesInfo()
	rootCfg := types.Config{GoVersion: "go1.26", Sizes: sizes, Importer: imp}
	rootPkg, err := rootCfg.Check(rootPkgName, fs, rootFiles, rootInfo)
	if err != nil {
		return nil, Diagnostic{dir, "S03", err.Error()}
	}
	if rootPkgName == "main" {
		if _, ok := rootPkg.Scope().Lookup("main").(*types.Func); !ok {
			return nil, Diagnostic{dir, "S02", "missing func main()"}
		}
	}
	rp := &Package{
		ImportPath: rootPkgName,
		Dir:        dir,
		Name:       rootPkgName,
		Files:      rootFiles,
		Types:      rootPkg,
		Info:       rootInfo,
		Root:       true,
	}
	prog.Sources = append(prog.Sources, rootSources...)
	sort.Slice(prog.Sources, func(i, j int) bool { return prog.Sources[i].Name < prog.Sources[j].Name })
	prog.Packages = append(prog.Packages, rp)
	prog.InternalByPkg[rootPkg] = rp

	deps := make([]Dependency, 0, len(extUsed))
	for impPath := range extUsed {
		lp := listed[impPath]
		d := Dependency{
			ImportPath: impPath,
			Standard:   lp.Standard,
		}
		if lp.Module != nil {
			d.Module = lp.Module.Path
			d.Version = lp.Module.Version
		}
		deps = append(deps, d)
	}
	sort.Slice(deps, func(i, j int) bool { return deps[i].ImportPath < deps[j].ImportPath })
	prog.Dependencies = deps

	verifiedDeps, err := loadVerifiedDepCerts(listed, extUsed, opts, prog.ExplicitBoundaries, prog.OpaqueTypes, prog.OpaqueFields)
	if err != nil {
		return nil, err
	}
	prog.VerifiedDeps = verifiedDeps

	return prog, nil
}

func newTypesInfo() *types.Info {
	return &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
		Instances:  make(map[*ast.Ident]types.Instance),
	}
}

// ExpandTargets expands a directory or Go-style "./..." / "<dir>/..." pattern
// into a deterministic sorted list of package directories containing non-test Go sources.
func ExpandTargets(pattern string) ([]string, error) {
	if pattern != "..." && !strings.HasSuffix(pattern, "/...") && !strings.HasSuffix(pattern, string(filepath.Separator)+"...") {
		return []string{pattern}, nil
	}
	base := "."
	if pattern != "..." {
		base = strings.TrimSuffix(pattern, "/...")
		base = strings.TrimSuffix(base, string(filepath.Separator)+"...")
		if base == "" {
			base = "."
		}
	}
	info, err := os.Lstat(base)
	if err != nil {
		return nil, err
	}
	if !info.IsDir() {
		return nil, Diagnostic{base, "S02", "expected a directory for ./... target"}
	}
	var dirs []string
	err = filepath.WalkDir(base, func(path string, d os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.Type()&os.ModeSymlink != 0 {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if !d.IsDir() {
			return nil
		}
		name := d.Name()
		if path != base && (strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") || name == "vendor" || name == "testdata" || name == "node_modules") {
			return filepath.SkipDir
		}
		entries, err := os.ReadDir(path)
		if err != nil {
			return err
		}
		for _, e := range entries {
			if e.IsDir() || e.Type()&os.ModeSymlink != 0 {
				continue
			}
			n := e.Name()
			if strings.HasSuffix(n, ".go") && !strings.HasSuffix(n, "_test.go") {
				dirs = append(dirs, path)
				break
			}
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	if len(dirs) == 0 {
		return nil, Diagnostic{pattern, "S02", "no Go packages found matching " + pattern}
	}
	sort.Strings(dirs)
	return dirs, nil
}
