package loader

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

const DefaultCertFile = "golemm.cert.json"

type ModuleExports struct {
	OpaqueTypes  []OpaqueType  `json:",omitempty"`
	OpaqueFields []OpaqueField `json:",omitempty"`
	Contracts    []Boundary    `json:",omitempty"`
}

type VerifiedDep struct {
	ImportPath   string
	CertSHA256   string
	TheorySHA256 string
	Profile      string
}

type depCertJSON struct {
	Profile      string         `json:"Profile"`
	Target       string         `json:"Target"`
	Toolchain    string         `json:"Toolchain"`
	PackagePath  string         `json:"PackagePath"`
	Sources      []Source       `json:"Sources"`
	Exports      *ModuleExports `json:"Exports"`
	Lean         string         `json:"Lean"`
	TheorySHA256 string         `json:"TheorySHA256"`
}

// detectModuleImportPath resolves the Go import path for dir by walking up at most
// four parent directories for a go.mod file. Returns "" if no go.mod is found.
func detectModuleImportPath(dir string) string {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	cur := abs
	for depth := 0; depth <= 4; depth++ {
		modPath := filepath.Join(cur, "go.mod")
		info, err := os.Lstat(modPath)
		if err == nil && info.Mode().IsRegular() {
			data, err := os.ReadFile(modPath)
			if err != nil {
				return ""
			}
			for line := range strings.SplitSeq(string(data), "\n") {
				line = strings.TrimSpace(line)
				if strings.HasPrefix(line, "module ") {
					mod := strings.TrimSpace(strings.TrimPrefix(line, "module "))
					if i := strings.Index(mod, "//"); i >= 0 {
						mod = strings.TrimSpace(mod[:i])
					}
					mod = strings.Trim(mod, `"`)
					if mod == "" {
						return ""
					}
					rel, err := filepath.Rel(cur, abs)
					if err != nil || rel == "." {
						return mod
					}
					return mod + "/" + filepath.ToSlash(rel)
				}
			}
			return ""
		}
		if _, err := os.Lstat(filepath.Join(cur, ".git")); err == nil {
			break
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			break
		}
		cur = parent
	}
	return ""
}

func readDepCertFile(path string) (depCertJSON, string, error) {
	info, err := os.Lstat(path)
	if err != nil {
		return depCertJSON{}, "", err
	}
	if info.Mode()&os.ModeSymlink != 0 || !info.Mode().IsRegular() {
		return depCertJSON{}, "", Diagnostic{path, "S20", "dependency certificate must be a regular file without symlinks"}
	}
	raw, err := os.ReadFile(path)
	if err != nil {
		return depCertJSON{}, "", err
	}
	var cert depCertJSON
	if err := json.Unmarshal(raw, &cert); err != nil {
		return depCertJSON{}, "", Diagnostic{path, "S20", fmt.Sprintf("invalid dependency certificate JSON: %v", err)}
	}
	sum := fmt.Sprintf("%x", sha256.Sum256(raw))
	return cert, sum, nil
}

func scanDirSourceHashes(dir, prefix string) ([]Source, error) {
	root, err := os.Lstat(dir)
	if err != nil {
		return nil, err
	}
	if !root.IsDir() {
		return nil, Diagnostic{dir, "S20", "verified dependency directory is not a regular directory"}
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	var srcs []Source
	for _, e := range entries {
		name := e.Name()
		if e.Type()&os.ModeSymlink != 0 {
			return nil, Diagnostic{filepath.Join(dir, name), "S20", "symbolic link in verified dependency package"}
		}
		if e.IsDir() {
			continue
		}
		switch strings.ToLower(filepath.Ext(name)) {
		case ".go":
		case ".s", ".sx", ".o", ".a", ".syso", ".c", ".cc", ".cxx", ".cpp", ".h", ".hpp", ".hh", ".hxx", ".f", ".for", ".f90", ".m", ".swig", ".swigcxx":
			return nil, Diagnostic{filepath.Join(dir, name), "S20", "foreign code or object file in verified dependency"}
		default:
			continue
		}
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		if !fileName.MatchString(name) || hasPlatformSuffix(name) || !e.Type().IsRegular() {
			return nil, Diagnostic{filepath.Join(dir, name), "S20", "unexpected Go source file in verified dependency"}
		}
		data, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			return nil, err
		}
		display := name
		if prefix != "" {
			display = prefix + "/" + name
		}
		srcs = append(srcs, Source{Name: display, SHA256: fmt.Sprintf("%x", sha256.Sum256(data))})
	}
	return srcs, nil
}

func validateDepCertHeader(path string, cert depCertJSON, opts Options) error {
	expectedProfile := opts.ExpectedProfile
	if expectedProfile == "" {
		expectedProfile = "golemm/0.5"
	}
	if cert.Profile != expectedProfile {
		return Diagnostic{path, "S20", fmt.Sprintf("dependency certificate profile %q does not match %q", cert.Profile, expectedProfile)}
	}
	switch cert.Target {
	case "linux/amd64", "linux/arm64", "darwin/arm64":
	default:
		return Diagnostic{path, "S20", fmt.Sprintf("dependency certificate target %q is unsupported", cert.Target)}
	}
	if !toolchain.MatchString(cert.Toolchain) {
		return Diagnostic{path, "S20", fmt.Sprintf("dependency certificate toolchain %q is outside go1.26.x", cert.Toolchain)}
	}
	if opts.ExpectedLeanVersion != "" && cert.Lean != opts.ExpectedLeanVersion {
		return Diagnostic{path, "S20", fmt.Sprintf("dependency certificate Lean %q does not match %q", cert.Lean, opts.ExpectedLeanVersion)}
	}
	if opts.ExpectedTheorySHA256 != "" && cert.TheorySHA256 != opts.ExpectedTheorySHA256 {
		return Diagnostic{path, "S20", "dependency certificate TheorySHA256 does not match current Lean kernel"}
	}
	if cert.PackagePath == "" {
		return Diagnostic{path, "S20", "dependency certificate is missing PackagePath"}
	}
	if len(cert.Sources) == 0 {
		return Diagnostic{path, "S20", "dependency certificate has no recorded sources"}
	}
	if cert.Exports == nil {
		return Diagnostic{path, "S20", "dependency certificate has no Exports section"}
	}
	return nil
}

func validateAndMergeDepCert(
	path string,
	impPath string,
	lp listPkg,
	listed map[string]listPkg,
	cert depCertJSON,
	certSHA string,
	opts Options,
	boundaries map[BoundaryKey]Boundary,
	opaques map[OpaqueKey]OpaqueType,
	opaqueFields map[OpaqueFieldKey]OpaqueField,
) (VerifiedDep, error) {
	if err := validateDepCertHeader(path, cert, opts); err != nil {
		return VerifiedDep{}, err
	}
	if cert.PackagePath != impPath {
		return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("dependency certificate PackagePath %q does not match imported package %q", cert.PackagePath, impPath)}
	}

	// Verify exact source hashes for the root package dir and any internal subpackages listed in cert.Sources.
	subPkgs := make(map[string]bool)
	for _, s := range cert.Sources {
		if idx := strings.LastIndex(s.Name, "/"); idx > 0 {
			subPkgs[s.Name[:idx]] = true
		}
	}
	actualSources, err := scanDirSourceHashes(lp.Dir, "")
	if err != nil {
		return VerifiedDep{}, err
	}
	for sub := range subPkgs {
		subLP, ok := listed[sub]
		if !ok || subLP.Dir == "" {
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("verified dependency subpackage %q could not be resolved", sub)}
		}
		subSrcs, err := scanDirSourceHashes(subLP.Dir, sub)
		if err != nil {
			return VerifiedDep{}, err
		}
		actualSources = append(actualSources, subSrcs...)
	}
	sort.Slice(actualSources, func(i, j int) bool { return actualSources[i].Name < actualSources[j].Name })
	expectedSources := append([]Source(nil), cert.Sources...)
	sort.Slice(expectedSources, func(i, j int) bool { return expectedSources[i].Name < expectedSources[j].Name })
	if len(actualSources) != len(expectedSources) {
		return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("verified dependency %s source set changed (%d files vs %d certified)", impPath, len(actualSources), len(expectedSources))}
	}
	for i := range actualSources {
		if actualSources[i] != expectedSources[i] {
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("verified dependency %s source hash mismatch for %s", impPath, actualSources[i].Name)}
		}
	}

	for _, ot := range cert.Exports.OpaqueTypes {
		if ot.Package != impPath || ot.Name == "" {
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported opaque type %s.%s", ot.Package, ot.Name)}
		}
		switch ot.Mode {
		case OpaqueValue, OpaqueConfined, OpaqueShared:
		default:
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported opaque type mode %q", ot.Mode)}
		}
		key := OpaqueKey{Package: impPath, Name: ot.Name, Pointer: ot.Pointer}
		opaques[key] = OpaqueType{
			Package:     impPath,
			Name:        ot.Name,
			Pointer:     ot.Pointer,
			Mode:        ot.Mode,
			Allocatable: ot.Allocatable,
			Source:      "verified_cert",
		}
	}

	for _, of := range cert.Exports.OpaqueFields {
		if of.Package != impPath || of.TypeName == "" || of.Field == "" {
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported opaque field %s.%s.%s", of.Package, of.TypeName, of.Field)}
		}
		if len(of.Boundary.Args) != 1 || len(of.Boundary.Returns) != 1 {
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported opaque field signature %s.%s.%s", of.Package, of.TypeName, of.Field)}
		}
		switch of.Boundary.Args[0] {
		case ArgData, ArgBorrow, ArgShared:
		default:
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported opaque field receiver mode %q", of.Boundary.Args[0])}
		}
		switch of.Boundary.Returns[0] {
		case RetData, RetError, RetFreshChannel, RetFreshShared:
		default:
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported opaque field return mode %q", of.Boundary.Returns[0])}
		}
		sym := of.TypeName + "." + of.Field
		fkey := OpaqueFieldKey{Package: impPath, TypeName: of.TypeName, Field: of.Field}
		opaqueFields[fkey] = OpaqueField{
			Package:  impPath,
			TypeName: of.TypeName,
			Field:    of.Field,
			Boundary: Boundary{
				ID:      BoundaryID(impPath, sym),
				Package: impPath,
				Symbol:  sym,
				Args:    []ArgMode{of.Boundary.Args[0]},
				Returns: []RetMode{of.Boundary.Returns[0]},
				Source:  "verified_cert",
			},
		}
	}

	for _, c := range cert.Exports.Contracts {
		if c.Package != impPath || c.Symbol == "" {
			return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported contract %s.%s", c.Package, c.Symbol)}
		}
		for _, m := range c.Args {
			switch m {
			case ArgData, ArgChannel, ArgShared, ArgCallback:
			case ArgRead, ArgBorrow, ArgMove:
				if c.AllowSpawn {
					return VerifiedDep{}, Diagnostic{path, "S20", "exported contract combines allow_spawn with private handle argument"}
				}
			default:
				return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported argument mode %q", m)}
			}
		}
		fallibles := 0
		hasErr := false
		for _, r := range c.Returns {
			switch r {
			case RetData, RetFreshHandle, RetFreshChannel, RetFreshShared:
			case RetError:
				hasErr = true
			case RetFallibleHandle, RetFallibleChannel, RetFallibleShared:
				fallibles++
			default:
				return VerifiedDep{}, Diagnostic{path, "S20", fmt.Sprintf("invalid exported return mode %q", r)}
			}
		}
		if fallibles > 1 || (fallibles == 1 && !hasErr) {
			return VerifiedDep{}, Diagnostic{path, "S20", "invalid exported fallible return tuple"}
		}
		key := BoundaryKey{Package: impPath, Symbol: c.Symbol}
		boundaries[key] = Boundary{
			ID:         BoundaryID(impPath, c.Symbol),
			Package:    impPath,
			Symbol:     c.Symbol,
			Args:       append([]ArgMode(nil), c.Args...),
			Variadic:   c.Variadic,
			Returns:    append([]RetMode(nil), c.Returns...),
			AllowSpawn: c.AllowSpawn,
			Source:     "verified_cert",
		}
	}

	return VerifiedDep{
		ImportPath:   impPath,
		CertSHA256:   certSHA,
		TheorySHA256: cert.TheorySHA256,
		Profile:      cert.Profile,
	}, nil
}

func loadVerifiedDepCerts(
	listed map[string]listPkg,
	extUsed map[string]bool,
	opts Options,
	boundaries map[BoundaryKey]Boundary,
	opaques map[OpaqueKey]OpaqueType,
	opaqueFields map[OpaqueFieldKey]OpaqueField,
) ([]VerifiedDep, error) {
	type parsedExplicit struct {
		path string
		cert depCertJSON
		sha  string
	}
	explicit := make(map[string]parsedExplicit, len(opts.DepCerts))
	for _, p := range opts.DepCerts {
		cert, sha, err := readDepCertFile(p)
		if err != nil {
			return nil, err
		}
		if err := validateDepCertHeader(p, cert, opts); err != nil {
			return nil, err
		}
		if _, dup := explicit[cert.PackagePath]; dup {
			return nil, Diagnostic{p, "S20", fmt.Sprintf("duplicate -dep-cert for package %s", cert.PackagePath)}
		}
		explicit[cert.PackagePath] = parsedExplicit{path: p, cert: cert, sha: sha}
	}

	extPaths := make([]string, 0, len(extUsed))
	for imp := range extUsed {
		extPaths = append(extPaths, imp)
	}
	sort.Strings(extPaths)

	var verified []VerifiedDep
	for _, impPath := range extPaths {
		lp := listed[impPath]
		if lp.Standard || lp.Dir == "" {
			continue
		}
		if exp, ok := explicit[impPath]; ok {
			vd, err := validateAndMergeDepCert(exp.path, impPath, lp, listed, exp.cert, exp.sha, opts, boundaries, opaques, opaqueFields)
			if err != nil {
				return nil, err
			}
			verified = append(verified, vd)
			continue
		}
		autoPath := filepath.Join(lp.Dir, DefaultCertFile)
		info, err := os.Lstat(autoPath)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			return nil, err
		}
		if info.Mode()&os.ModeSymlink != 0 || !info.Mode().IsRegular() {
			return nil, Diagnostic{autoPath, "S20", "auto-discovered golemm.cert.json must be a regular file without symlinks"}
		}
		cert, sha, err := readDepCertFile(autoPath)
		if err != nil {
			return nil, err
		}
		vd, err := validateAndMergeDepCert(autoPath, impPath, lp, listed, cert, sha, opts, boundaries, opaques, opaqueFields)
		if err != nil {
			return nil, err
		}
		verified = append(verified, vd)
	}
	sort.Slice(verified, func(i, j int) bool { return verified[i].ImportPath < verified[j].ImportPath })
	return verified, nil
}
