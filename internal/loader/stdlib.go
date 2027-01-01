package loader

import (
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

type OpaqueMode string

const (
	OpaqueValue    OpaqueMode = "value"
	OpaqueConfined OpaqueMode = "confined"
	OpaqueShared   OpaqueMode = "shared"
)

type OpaqueKey struct {
	Package string
	Name    string
	Pointer bool
}

type OpaqueType struct {
	Package     string
	Name        string
	Pointer     bool `json:",omitempty"`
	Mode        OpaqueMode
	Allocatable bool   `json:",omitempty"`
	Source      string `json:",omitempty"`
}

type OpaqueFieldKey struct {
	Package  string
	TypeName string
	Field    string
}

type OpaqueField struct {
	Package  string
	TypeName string
	Field    string
	Boundary Boundary
}

type ConstructorField struct {
	Name string
	Mode ArgMode
}

type OpaqueConstructor struct {
	Package  string
	TypeName string
	Required []string
	Fields   []ConstructorField
	Boundary Boundary
}

func OpaqueTag(k OpaqueKey) int {
	p := ""
	if k.Pointer {
		p = "*"
	}
	return 1000000 + BoundaryID(k.Package, p+k.Name)%100000000
}

// TypeKey returns a canonical string representation of a concrete Go type.
func TypeKey(t types.Type) string {
	if t == nil {
		return ""
	}
	return types.TypeString(types.Unalias(t), func(p *types.Package) string {
		if p == nil {
			return ""
		}
		return p.Path()
	})
}

// MonoTag returns the nominal struct tag for a named type, distinguishing
// concrete monomorphizations of generic structs.
func MonoTag(named *types.Named) int {
	if named == nil {
		return 100
	}
	targs := named.TypeArgs()
	if targs == nil || targs.Len() == 0 {
		return 100 + int(named.Obj().Pos())
	}
	parts := make([]string, targs.Len())
	for i := 0; i < targs.Len(); i++ {
		parts[i] = TypeKey(targs.At(i))
	}
	pkgPath := ""
	if named.Obj().Pkg() != nil {
		pkgPath = named.Obj().Pkg().Path()
	}
	return 200000000 + BoundaryID(pkgPath, named.Obj().Name()+"["+strings.Join(parts, ",")+"]")%100000000
}

// MonoSigID returns the Lean signature ID for an internal function or method,
// distinguishing concrete monomorphizations of generic declarations.
func MonoSigID(fn *types.Func, targs []types.Type) int {
	if len(targs) == 0 {
		return int(fn.Pos())
	}
	parts := make([]string, len(targs))
	for i, ta := range targs {
		parts[i] = TypeKey(ta)
	}
	pkgPath := ""
	if fn.Pkg() != nil {
		pkgPath = fn.Pkg().Path()
	}
	sym := fn.Name() + "@" + strconv.Itoa(int(fn.Pos())) + "[" + strings.Join(parts, ",") + "]"
	return 500000000 + BoundaryID(pkgPath, sym)%400000000
}

// ClosureSigID returns the Lean signature ID for a lambda-lifted closure,
// distinct across monomorphizations of its enclosing function.
func ClosureSigID(pos token.Pos, monoKey string) int {
	if monoKey == "" {
		return int(pos)
	}
	return 900000000 + BoundaryID(monoKey, strconv.Itoa(int(pos)))%100000000
}

// HasTypeParam reports whether t contains any uninstantiated generic type parameter.
func HasTypeParam(t types.Type) bool {
	if t == nil {
		return false
	}
	switch x := types.Unalias(t).(type) {
	case *types.TypeParam:
		return true
	case *types.Pointer:
		return HasTypeParam(x.Elem())
	case *types.Slice:
		return HasTypeParam(x.Elem())
	case *types.Array:
		return HasTypeParam(x.Elem())
	case *types.Map:
		return HasTypeParam(x.Key()) || HasTypeParam(x.Elem())
	case *types.Chan:
		return HasTypeParam(x.Elem())
	case *types.Tuple:
		for i := 0; i < x.Len(); i++ {
			if HasTypeParam(x.At(i).Type()) {
				return true
			}
		}
	case *types.Signature:
		if x.Recv() != nil && HasTypeParam(x.Recv().Type()) {
			return true
		}
		return HasTypeParam(x.Params()) || HasTypeParam(x.Results())
	case *types.Named:
		targs := x.TypeArgs()
		for i := 0; targs != nil && i < targs.Len(); i++ {
			if HasTypeParam(targs.At(i)) {
				return true
			}
		}
	}
	return false
}

// SubstType substitutes generic type parameters in t according to env.
func SubstType(t types.Type, env map[*types.TypeParam]types.Type) types.Type {
	if len(env) == 0 || t == nil {
		return t
	}
	switch x := t.(type) {
	case *types.TypeParam:
		if sub, ok := env[x]; ok {
			return sub
		}
		return x
	case *types.Alias:
		return SubstType(types.Unalias(x), env)
	case *types.Basic:
		return x
	case *types.Pointer:
		el := SubstType(x.Elem(), env)
		if el == x.Elem() {
			return x
		}
		return types.NewPointer(el)
	case *types.Slice:
		el := SubstType(x.Elem(), env)
		if el == x.Elem() {
			return x
		}
		return types.NewSlice(el)
	case *types.Array:
		el := SubstType(x.Elem(), env)
		if el == x.Elem() {
			return x
		}
		return types.NewArray(el, x.Len())
	case *types.Map:
		k := SubstType(x.Key(), env)
		v := SubstType(x.Elem(), env)
		if k == x.Key() && v == x.Elem() {
			return x
		}
		return types.NewMap(k, v)
	case *types.Chan:
		el := SubstType(x.Elem(), env)
		if el == x.Elem() {
			return x
		}
		return types.NewChan(x.Dir(), el)
	case *types.Tuple:
		changed := false
		vars := make([]*types.Var, x.Len())
		for i := 0; i < x.Len(); i++ {
			v := x.At(i)
			nt := SubstType(v.Type(), env)
			if nt != v.Type() {
				changed = true
				vars[i] = types.NewParam(v.Pos(), v.Pkg(), v.Name(), nt)
			} else {
				vars[i] = v
			}
		}
		if !changed {
			return x
		}
		return types.NewTuple(vars...)
	case *types.Signature:
		changed := false
		recv := x.Recv()
		if recv != nil {
			nt := SubstType(recv.Type(), env)
			if nt != recv.Type() {
				changed = true
				recv = types.NewParam(recv.Pos(), recv.Pkg(), recv.Name(), nt)
			}
		}
		params := SubstType(x.Params(), env).(*types.Tuple)
		if params != x.Params() {
			changed = true
		}
		results := SubstType(x.Results(), env).(*types.Tuple)
		if results != x.Results() {
			changed = true
		}
		if !changed {
			return x
		}
		return types.NewSignatureType(recv, nil, nil, params, results, x.Variadic())
	case *types.Named:
		targs := x.TypeArgs()
		if targs == nil || targs.Len() == 0 {
			return x
		}
		changed := false
		next := make([]types.Type, targs.Len())
		for i := 0; i < targs.Len(); i++ {
			ta := targs.At(i)
			nt := SubstType(ta, env)
			if nt != ta {
				changed = true
			}
			next[i] = nt
		}
		if !changed {
			return x
		}
		inst, err := types.Instantiate(nil, x.Origin(), next, false)
		if err != nil {
			return x
		}
		return inst
	default:
		return t
	}
}

// ResolveBoundary produces the specialized boundary and ordered active fields
// for an opaque constructor given the set of provided field names. Omitted
// optional non-data fields (ArgShared/ArgMove/ArgBorrow/ArgRead) are excluded
// rather than encoded as dummy data constants, keeping role contracts sound.
func (oc OpaqueConstructor) ResolveBoundary(provided map[string]bool) (Boundary, []ConstructorField) {
	req := make(map[string]bool, len(oc.Required))
	for _, r := range oc.Required {
		req[r] = true
	}
	active := make([]ConstructorField, 0, len(oc.Fields))
	modes := make([]ArgMode, 0, len(oc.Fields))
	sym := oc.Boundary.Symbol
	for _, f := range oc.Fields {
		if f.Mode == ArgData || provided[f.Name] {
			active = append(active, f)
			modes = append(modes, f.Mode)
			if f.Mode != ArgData && !req[f.Name] {
				sym += "+" + f.Name
			}
		}
	}
	b := oc.Boundary
	b.Symbol = sym
	b.ID = BoundaryID(b.Package, sym)
	b.Args = modes
	return b, active
}

// MatchOpaqueType resolves a Go type to a declared opaque external type.
func (p *Program) MatchOpaqueType(t types.Type) (OpaqueType, OpaqueKey, bool) {
	if p == nil || t == nil {
		return OpaqueType{}, OpaqueKey{}, false
	}
	u := types.Unalias(t)
	ptr := false
	if pt, ok := u.(*types.Pointer); ok {
		ptr = true
		u = types.Unalias(pt.Elem())
	}
	named, ok := u.(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return OpaqueType{}, OpaqueKey{}, false
	}
	named = named.Origin()
	key := OpaqueKey{
		Package: named.Obj().Pkg().Path(),
		Name:    named.Obj().Name(),
		Pointer: ptr,
	}
	ot, ok := p.OpaqueTypes[key]
	return ot, key, ok
}

// MatchOpaqueField resolves a read-only field selection on a declared opaque external type.
func (p *Program) MatchOpaqueField(recvType types.Type, field string) (OpaqueField, OpaqueType, OpaqueKey, bool) {
	ot, key, ok := p.MatchOpaqueType(recvType)
	if !ok {
		return OpaqueField{}, OpaqueType{}, OpaqueKey{}, false
	}
	of, ok := p.OpaqueFields[OpaqueFieldKey{Package: key.Package, TypeName: key.Name, Field: field}]
	return of, ot, key, ok
}

// MatchReadOnlyGlobal resolves an audited read-only external package variable.
func (p *Program) MatchReadOnlyGlobal(pkgPath, name string) (Boundary, bool) {
	if p == nil {
		return Boundary{}, false
	}
	b, ok := p.ReadOnlyGlobals[BoundaryKey{Package: pkgPath, Symbol: name}]
	return b, ok
}

// MatchOpaqueConstructor resolves an audited &pkg.Type{...} composite constructor.
func (p *Program) MatchOpaqueConstructor(t types.Type) (OpaqueConstructor, OpaqueType, OpaqueKey, bool) {
	ot, key, ok := p.MatchOpaqueType(t)
	if !ok {
		return OpaqueConstructor{}, OpaqueType{}, OpaqueKey{}, false
	}
	oc, ok := p.OpaqueConstructors[key]
	return oc, ot, key, ok
}

func StdlibOpaqueTypes() map[OpaqueKey]OpaqueType {
	specs := []OpaqueType{
		// Pure immutable value types
		{Package: "time", Name: "Time", Mode: OpaqueValue},
		{Package: "time", Name: "Duration", Mode: OpaqueValue},
		{Package: "io/fs", Name: "FileMode", Mode: OpaqueValue},
		{Package: "net/netip", Name: "Addr", Mode: OpaqueValue},
		{Package: "net/netip", Name: "AddrPort", Mode: OpaqueValue},
		{Package: "net", Name: "Addr", Mode: OpaqueValue},
		{Package: "crypto/tls", Name: "Certificate", Mode: OpaqueValue},
		{Package: "encoding/binary", Name: "ByteOrder", Mode: OpaqueValue},
		{Package: "encoding/binary", Name: "AppendByteOrder", Mode: OpaqueValue},
		{Package: "encoding/binary", Name: "bigEndian", Mode: OpaqueValue},
		{Package: "encoding/binary", Name: "littleEndian", Mode: OpaqueValue},
		{Package: "encoding/binary", Name: "nativeEndian", Mode: OpaqueValue},
		{Package: "os", Name: "Signal", Mode: OpaqueValue},
		{Package: "syscall", Name: "Signal", Mode: OpaqueValue},
		// Thread-safe shared handles
		{Package: "github.com/myrk-kale/golemm/pkg/gsync", Name: "Locked", Pointer: true, Mode: OpaqueShared},
		{Package: "context", Name: "Context", Mode: OpaqueShared},
		{Package: "net", Name: "Listener", Mode: OpaqueShared},
		{Package: "net", Name: "Dialer", Pointer: true, Mode: OpaqueShared},
		{Package: "crypto/tls", Name: "Config", Pointer: true, Mode: OpaqueShared},
		{Package: "net/http", Name: "Handler", Mode: OpaqueShared},
		{Package: "net/http", Name: "RoundTripper", Mode: OpaqueShared},
		{Package: "net/http", Name: "Transport", Pointer: true, Mode: OpaqueShared},
		{Package: "net/http", Name: "ServeMux", Pointer: true, Mode: OpaqueShared},
		{Package: "net/http", Name: "Client", Pointer: true, Mode: OpaqueShared},
		{Package: "net/http", Name: "Server", Pointer: true, Mode: OpaqueShared},
		{Package: "database/sql", Name: "DB", Pointer: true, Mode: OpaqueShared},
		{Package: "log/slog", Name: "Logger", Pointer: true, Mode: OpaqueShared},
		{Package: "regexp", Name: "Regexp", Pointer: true, Mode: OpaqueShared},
		{Package: "sync", Name: "WaitGroup", Pointer: true, Mode: OpaqueShared, Allocatable: true},
		{Package: "sync/atomic", Name: "Int64", Pointer: true, Mode: OpaqueShared, Allocatable: true},
		{Package: "sync/atomic", Name: "Uint64", Pointer: true, Mode: OpaqueShared, Allocatable: true},
		{Package: "sync/atomic", Name: "Int32", Pointer: true, Mode: OpaqueShared, Allocatable: true},
		{Package: "sync/atomic", Name: "Uint32", Pointer: true, Mode: OpaqueShared, Allocatable: true},
		{Package: "sync/atomic", Name: "Bool", Pointer: true, Mode: OpaqueShared, Allocatable: true},
		{Package: "encoding/base64", Name: "Encoding", Pointer: true, Mode: OpaqueShared},
		// Thread-confined handles
		{Package: "context", Name: "CancelFunc", Mode: OpaqueConfined},
		{Package: "net", Name: "Conn", Mode: OpaqueConfined},
		{Package: "crypto/tls", Name: "Conn", Pointer: true, Mode: OpaqueConfined},
		{Package: "crypto/x509", Name: "CertPool", Pointer: true, Mode: OpaqueConfined},
		{Package: "net/http", Name: "ResponseWriter", Mode: OpaqueConfined},
		{Package: "net/http", Name: "Request", Pointer: true, Mode: OpaqueConfined},
		{Package: "net/http", Name: "Header", Mode: OpaqueConfined},
		{Package: "net/http", Name: "Response", Pointer: true, Mode: OpaqueConfined},
		{Package: "net/url", Name: "URL", Pointer: true, Mode: OpaqueConfined},
		{Package: "net/url", Name: "Values", Mode: OpaqueConfined},
		{Package: "database/sql", Name: "Tx", Pointer: true, Mode: OpaqueConfined},
		{Package: "database/sql", Name: "Rows", Pointer: true, Mode: OpaqueConfined},
		{Package: "database/sql", Name: "Row", Pointer: true, Mode: OpaqueConfined},
		{Package: "database/sql", Name: "Result", Mode: OpaqueConfined},
		{Package: "os", Name: "File", Pointer: true, Mode: OpaqueConfined},
		{Package: "io/fs", Name: "FileInfo", Mode: OpaqueConfined},
		{Package: "io/fs", Name: "DirEntry", Mode: OpaqueConfined},
		{Package: "bytes", Name: "Buffer", Pointer: true, Mode: OpaqueConfined, Allocatable: true},
		{Package: "bytes", Name: "Reader", Pointer: true, Mode: OpaqueConfined},
		{Package: "strings", Name: "Builder", Pointer: true, Mode: OpaqueConfined, Allocatable: true},
		{Package: "strings", Name: "Reader", Pointer: true, Mode: OpaqueConfined},
		{Package: "bufio", Name: "Scanner", Pointer: true, Mode: OpaqueConfined},
		{Package: "bufio", Name: "Reader", Pointer: true, Mode: OpaqueConfined},
		{Package: "bufio", Name: "Writer", Pointer: true, Mode: OpaqueConfined},
		{Package: "bufio", Name: "ReadWriter", Pointer: true, Mode: OpaqueConfined},
		{Package: "compress/gzip", Name: "Writer", Pointer: true, Mode: OpaqueConfined},
		{Package: "compress/gzip", Name: "Reader", Pointer: true, Mode: OpaqueConfined},
		{Package: "encoding/json", Name: "Encoder", Pointer: true, Mode: OpaqueConfined},
		{Package: "encoding/json", Name: "Decoder", Pointer: true, Mode: OpaqueConfined},
		{Package: "encoding/csv", Name: "Reader", Pointer: true, Mode: OpaqueConfined},
		{Package: "encoding/csv", Name: "Writer", Pointer: true, Mode: OpaqueConfined},
		{Package: "hash", Name: "Hash", Mode: OpaqueConfined},
		{Package: "time", Name: "Ticker", Pointer: true, Mode: OpaqueConfined},
		{Package: "time", Name: "Timer", Pointer: true, Mode: OpaqueConfined},
		{Package: "io", Name: "ReadCloser", Mode: OpaqueConfined},
		{Package: "io", Name: "Reader", Mode: OpaqueConfined},
		{Package: "io", Name: "Writer", Mode: OpaqueConfined},
		{Package: "io", Name: "Closer", Mode: OpaqueConfined},
	}
	out := make(map[OpaqueKey]OpaqueType, len(specs))
	for _, s := range specs {
		s.Source = "stdlib"
		out[OpaqueKey{Package: s.Package, Name: s.Name, Pointer: s.Pointer}] = s
	}
	return out
}

func StdlibOpaqueFields() map[OpaqueFieldKey]OpaqueField {
	mk := func(pkg, typeName, field string, recvMode ArgMode, retMode RetMode) OpaqueField {
		sym := typeName + "." + field
		return OpaqueField{
			Package:  pkg,
			TypeName: typeName,
			Field:    field,
			Boundary: Boundary{
				ID:      BoundaryID(pkg, sym),
				Package: pkg,
				Symbol:  sym,
				Args:    []ArgMode{recvMode},
				Returns: []RetMode{retMode},
				Source:  "stdlib",
			},
		}
	}
	list := []OpaqueField{
		// net/http.Request
		mk("net/http", "Request", "Method", ArgBorrow, RetData),
		mk("net/http", "Request", "Host", ArgBorrow, RetData),
		mk("net/http", "Request", "Proto", ArgBorrow, RetData),
		mk("net/http", "Request", "ProtoMajor", ArgBorrow, RetData),
		mk("net/http", "Request", "ProtoMinor", ArgBorrow, RetData),
		mk("net/http", "Request", "RemoteAddr", ArgBorrow, RetData),
		mk("net/http", "Request", "RequestURI", ArgBorrow, RetData),
		mk("net/http", "Request", "ContentLength", ArgBorrow, RetData),
		mk("net/http", "Request", "URL", ArgBorrow, RetFreshHandle),
		mk("net/http", "Request", "Body", ArgBorrow, RetFreshHandle),
		mk("net/http", "Request", "Header", ArgBorrow, RetFreshHandle),
		// net/url.URL
		mk("net/url", "URL", "Scheme", ArgBorrow, RetData),
		mk("net/url", "URL", "Host", ArgBorrow, RetData),
		mk("net/url", "URL", "Path", ArgBorrow, RetData),
		mk("net/url", "URL", "RawPath", ArgBorrow, RetData),
		mk("net/url", "URL", "RawQuery", ArgBorrow, RetData),
		mk("net/url", "URL", "Fragment", ArgBorrow, RetData),
		// net/http.Response
		mk("net/http", "Response", "Status", ArgBorrow, RetData),
		mk("net/http", "Response", "StatusCode", ArgBorrow, RetData),
		mk("net/http", "Response", "Proto", ArgBorrow, RetData),
		mk("net/http", "Response", "ProtoMajor", ArgBorrow, RetData),
		mk("net/http", "Response", "ProtoMinor", ArgBorrow, RetData),
		mk("net/http", "Response", "ContentLength", ArgBorrow, RetData),
		mk("net/http", "Response", "Body", ArgBorrow, RetFreshHandle),
		mk("net/http", "Response", "Header", ArgBorrow, RetFreshHandle),
		// time.Ticker & time.Timer
		mk("time", "Ticker", "C", ArgBorrow, RetFreshChannel),
		mk("time", "Timer", "C", ArgBorrow, RetFreshChannel),
	}
	out := make(map[OpaqueFieldKey]OpaqueField, len(list))
	for _, f := range list {
		out[OpaqueFieldKey{Package: f.Package, TypeName: f.TypeName, Field: f.Field}] = f
	}
	return out
}

func StdlibReadOnlyGlobals() map[BoundaryKey]Boundary {
	mk := func(pkg, sym string, ret RetMode) Boundary {
		return Boundary{
			ID:      BoundaryID(pkg, sym),
			Package: pkg,
			Symbol:  sym,
			Returns: []RetMode{ret},
			Source:  "stdlib",
		}
	}
	list := []Boundary{
		mk("database/sql", "ErrNoRows", RetError),
		mk("database/sql", "ErrTxDone", RetError),
		mk("database/sql", "ErrConnDone", RetError),
		mk("io", "EOF", RetError),
		mk("io", "ErrUnexpectedEOF", RetError),
		mk("io", "Discard", RetFreshHandle),
		mk("net", "ErrClosed", RetError),
		mk("context", "Canceled", RetError),
		mk("context", "DeadlineExceeded", RetError),
		mk("net/http", "ErrServerClosed", RetError),
		mk("encoding/binary", "BigEndian", RetData),
		mk("encoding/binary", "LittleEndian", RetData),
		mk("encoding/binary", "NativeEndian", RetData),
		mk("os", "ErrNotExist", RetError),
		mk("os", "ErrExist", RetError),
		mk("os", "ErrPermission", RetError),
		mk("os", "ErrClosed", RetError),
		mk("os", "Interrupt", RetData),
		mk("os", "Kill", RetData),
		mk("os", "Stdin", RetFreshHandle),
		mk("os", "Stdout", RetFreshHandle),
		mk("os", "Stderr", RetFreshHandle),
		mk("net/http", "DefaultClient", RetFreshShared),
		mk("encoding/base64", "StdEncoding", RetFreshShared),
		mk("encoding/base64", "URLEncoding", RetFreshShared),
		mk("encoding/base64", "RawStdEncoding", RetFreshShared),
		mk("encoding/base64", "RawURLEncoding", RetFreshShared),
	}
	out := make(map[BoundaryKey]Boundary, len(list))
	for _, b := range list {
		out[BoundaryKey{Package: b.Package, Symbol: b.Symbol}] = b
	}
	return out
}

func StdlibOpaqueConstructors() map[OpaqueKey]OpaqueConstructor {
	mkCtor := func(pkg, typeName string, required []string, fields []ConstructorField) OpaqueConstructor {
		args := make([]ArgMode, len(fields))
		for i, f := range fields {
			args[i] = f.Mode
		}
		sym := typeName + ".New"
		return OpaqueConstructor{
			Package:  pkg,
			TypeName: typeName,
			Required: required,
			Fields:   fields,
			Boundary: Boundary{
				ID:      BoundaryID(pkg, sym),
				Package: pkg,
				Symbol:  sym,
				Args:    args,
				Returns: []RetMode{RetFreshShared},
				Source:  "stdlib",
			},
		}
	}
	return map[OpaqueKey]OpaqueConstructor{
		{Package: "net/http", Name: "Server", Pointer: true}: mkCtor("net/http", "Server", []string{"Handler"}, []ConstructorField{
			{Name: "Handler", Mode: ArgShared},
			{Name: "Addr", Mode: ArgData},
			{Name: "TLSConfig", Mode: ArgShared},
			{Name: "ReadTimeout", Mode: ArgData},
			{Name: "ReadHeaderTimeout", Mode: ArgData},
			{Name: "WriteTimeout", Mode: ArgData},
			{Name: "IdleTimeout", Mode: ArgData},
			{Name: "MaxHeaderBytes", Mode: ArgData},
		}),
		{Package: "net/http", Name: "Client", Pointer: true}: mkCtor("net/http", "Client", nil, []ConstructorField{
			{Name: "Transport", Mode: ArgShared},
			{Name: "Timeout", Mode: ArgData},
		}),
		{Package: "net/http", Name: "Transport", Pointer: true}: mkCtor("net/http", "Transport", nil, []ConstructorField{
			{Name: "TLSClientConfig", Mode: ArgShared},
			{Name: "MaxIdleConns", Mode: ArgData},
			{Name: "MaxIdleConnsPerHost", Mode: ArgData},
			{Name: "MaxConnsPerHost", Mode: ArgData},
			{Name: "IdleConnTimeout", Mode: ArgData},
			{Name: "TLSHandshakeTimeout", Mode: ArgData},
			{Name: "ResponseHeaderTimeout", Mode: ArgData},
			{Name: "ExpectContinueTimeout", Mode: ArgData},
			{Name: "ForceAttemptHTTP2", Mode: ArgData},
			{Name: "DisableCompression", Mode: ArgData},
			{Name: "DisableKeepAlives", Mode: ArgData},
		}),
		{Package: "net", Name: "Dialer", Pointer: true}: mkCtor("net", "Dialer", nil, []ConstructorField{
			{Name: "Timeout", Mode: ArgData},
			{Name: "KeepAlive", Mode: ArgData},
		}),
		{Package: "crypto/tls", Name: "Config", Pointer: true}: mkCtor("crypto/tls", "Config", nil, []ConstructorField{
			{Name: "Certificates", Mode: ArgMove},
			{Name: "RootCAs", Mode: ArgMove},
			{Name: "NextProtos", Mode: ArgMove},
			{Name: "ServerName", Mode: ArgData},
			{Name: "MinVersion", Mode: ArgData},
			{Name: "MaxVersion", Mode: ArgData},
			{Name: "InsecureSkipVerify", Mode: ArgData},
		}),
	}
}

func StdlibBoundaries() map[BoundaryKey]Boundary {
	mk := func(pkg, sym string, args []ArgMode, variadic bool, rets []RetMode, allowSpawn bool) Boundary {
		return Boundary{
			ID:         BoundaryID(pkg, sym),
			Package:    pkg,
			Symbol:     sym,
			Args:       args,
			Variadic:   variadic,
			Returns:    rets,
			AllowSpawn: allowSpawn,
			Source:     "stdlib",
		}
	}
	list := []Boundary{
		// github.com/myrk-kale/golemm/pkg/gsync
		mk("github.com/myrk-kale/golemm/pkg/gsync", "NewLocked", []ArgMode{ArgMove}, false, []RetMode{RetFreshShared}, false),
		mk("github.com/myrk-kale/golemm/pkg/gsync", "Locked.With", []ArgMode{ArgShared, ArgCallback}, false, nil, false),
		mk("github.com/myrk-kale/golemm/pkg/gsync", "Locked.WithErr", []ArgMode{ArgShared, ArgCallback}, false, []RetMode{RetError}, false),
		mk("github.com/myrk-kale/golemm/pkg/gsync", "WithResult", []ArgMode{ArgShared, ArgCallback}, false, []RetMode{RetData}, false),
		mk("github.com/myrk-kale/golemm/pkg/gsync", "WithResultErr", []ArgMode{ArgShared, ArgCallback}, false, []RetMode{RetData, RetError}, false),
		// errors
		mk("errors", "New", []ArgMode{ArgData}, false, []RetMode{RetError}, false),
		mk("errors", "Is", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("errors", "Join", []ArgMode{ArgData}, true, []RetMode{RetError}, false),
		// fmt
		mk("fmt", "Errorf", []ArgMode{ArgData, ArgData}, true, []RetMode{RetError}, false),
		mk("fmt", "Sprint", []ArgMode{ArgData}, true, []RetMode{RetData}, false),
		mk("fmt", "Sprintf", []ArgMode{ArgData, ArgData}, true, []RetMode{RetData}, false),
		mk("fmt", "Sprintln", []ArgMode{ArgData}, true, []RetMode{RetData}, false),
		mk("fmt", "Print", []ArgMode{ArgData}, true, []RetMode{RetData, RetError}, false),
		mk("fmt", "Printf", []ArgMode{ArgData, ArgData}, true, []RetMode{RetData, RetError}, false),
		mk("fmt", "Println", []ArgMode{ArgData}, true, []RetMode{RetData, RetError}, false),
		mk("fmt", "Fprint", []ArgMode{ArgBorrow, ArgData}, true, []RetMode{RetData, RetError}, false),
		mk("fmt", "Fprintf", []ArgMode{ArgBorrow, ArgData, ArgData}, true, []RetMode{RetData, RetError}, false),
		mk("fmt", "Fprintln", []ArgMode{ArgBorrow, ArgData}, true, []RetMode{RetData, RetError}, false),
		// strconv
		mk("strconv", "Atoi", []ArgMode{ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("strconv", "ParseInt", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("strconv", "ParseUint", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("strconv", "ParseFloat", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("strconv", "ParseBool", []ArgMode{ArgData}, false, []RetMode{RetData, RetError}, false),
		// strings
		mk("strings", "Split", []ArgMode{ArgData, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("strings", "SplitN", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("strings", "Fields", []ArgMode{ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("strings", "Join", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("strings", "NewReader", []ArgMode{ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("strings", "Builder.WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("strings", "Builder.WriteByte", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("strings", "Builder.String", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("strings", "Builder.Len", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("strings", "Builder.Reset", []ArgMode{ArgBorrow}, false, nil, false),
		mk("strings", "Reader.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("strings", "Reader.Len", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		// bytes
		mk("bytes", "Equal", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Contains", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "HasPrefix", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "HasSuffix", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Index", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "TrimSpace", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "Clone", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "IndexByte", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("bytes", "Cut", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetFreshHandle, RetFreshHandle, RetData}, false),
		mk("bytes", "NewBuffer", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "NewBufferString", []ArgMode{ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "NewReader", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "Buffer.WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("bytes", "Buffer.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bytes", "Buffer.WriteByte", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("bytes", "Buffer.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bytes", "Buffer.ReadByte", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bytes", "Buffer.Grow", []ArgMode{ArgBorrow, ArgData}, false, nil, false),
		mk("bytes", "Buffer.String", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Buffer.Bytes", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "Buffer.Len", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Buffer.Reset", []ArgMode{ArgBorrow}, false, nil, false),
		mk("bytes", "Reader.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bytes", "Reader.Len", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		// bufio
		mk("bufio", "NewScanner", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "Scanner.Scan", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bufio", "Scanner.Text", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bufio", "Scanner.Bytes", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "Scanner.Err", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("bufio", "Scanner.Buffer", []ArgMode{ArgBorrow, ArgBorrow, ArgData}, false, nil, false),
		mk("bufio", "NewReader", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "NewReaderSize", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "NewWriter", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "NewWriterSize", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "NewReadWriter", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "Reader.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bufio", "Reader.ReadByte", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bufio", "Reader.ReadString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("bufio", "Reader.ReadBytes", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("bufio", "Reader.Peek", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("bufio", "Reader.Discard", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("bufio", "Reader.Buffered", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bufio", "Reader.Reset", []ArgMode{ArgBorrow, ArgBorrow}, false, nil, false),
		mk("bufio", "Writer.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bufio", "Writer.WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("bufio", "Writer.WriteByte", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("bufio", "Writer.Flush", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("bufio", "Writer.Buffered", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bufio", "Writer.Reset", []ArgMode{ArgBorrow, ArgBorrow}, false, nil, false),
		// compress/gzip
		mk("compress/gzip", "NewWriter", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("compress/gzip", "NewWriterLevel", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("compress/gzip", "NewReader", []ArgMode{ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("compress/gzip", "Writer.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("compress/gzip", "Writer.Flush", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("compress/gzip", "Writer.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("compress/gzip", "Writer.Reset", []ArgMode{ArgBorrow, ArgBorrow}, false, nil, false),
		mk("compress/gzip", "Reader.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("compress/gzip", "Reader.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("compress/gzip", "Reader.Reset", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetError}, false),
		// encoding/binary
		mk("encoding/binary", "Read", []ArgMode{ArgBorrow, ArgData, ArgBorrow}, false, []RetMode{RetError}, false),
		mk("encoding/binary", "Write", []ArgMode{ArgBorrow, ArgData, ArgRead}, false, []RetMode{RetError}, false),
		mk("encoding/binary", "PutUvarint", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "Uvarint", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetData}, false),
		mk("encoding/binary", "PutVarint", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "Varint", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetData}, false),
		mk("encoding/binary", "AppendUvarint", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "AppendVarint", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "ByteOrder.Uint16", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "ByteOrder.Uint32", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "ByteOrder.Uint64", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "ByteOrder.PutUint16", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "ByteOrder.PutUint32", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "ByteOrder.PutUint64", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "bigEndian.Uint16", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "bigEndian.Uint32", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "bigEndian.Uint64", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "bigEndian.PutUint16", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "bigEndian.PutUint32", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "bigEndian.PutUint64", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "bigEndian.AppendUint16", []ArgMode{ArgData, ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "bigEndian.AppendUint32", []ArgMode{ArgData, ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "bigEndian.AppendUint64", []ArgMode{ArgData, ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "littleEndian.Uint16", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "littleEndian.Uint32", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "littleEndian.Uint64", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "littleEndian.PutUint16", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "littleEndian.PutUint32", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "littleEndian.PutUint64", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "littleEndian.AppendUint16", []ArgMode{ArgData, ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "littleEndian.AppendUint32", []ArgMode{ArgData, ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "littleEndian.AppendUint64", []ArgMode{ArgData, ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/binary", "nativeEndian.Uint16", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "nativeEndian.Uint32", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "nativeEndian.Uint64", []ArgMode{ArgData, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/binary", "nativeEndian.PutUint16", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "nativeEndian.PutUint32", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		mk("encoding/binary", "nativeEndian.PutUint64", []ArgMode{ArgData, ArgBorrow, ArgData}, false, nil, false),
		// slices & maps (generic stdlib)
		mk("slices", "Sort", []ArgMode{ArgBorrow}, false, nil, false),
		mk("slices", "SortFunc", []ArgMode{ArgBorrow, ArgCallback}, false, nil, false),
		mk("slices", "IsSorted", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("slices", "Contains", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("slices", "Index", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("slices", "Equal", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("slices", "Clone", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("slices", "Reverse", []ArgMode{ArgBorrow}, false, nil, false),
		mk("slices", "Compact", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("slices", "BinarySearch", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetData}, false),
		mk("maps", "Clone", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("maps", "Copy", []ArgMode{ArgBorrow, ArgBorrow}, false, nil, false),
		mk("maps", "Equal", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("maps", "DeleteFunc", []ArgMode{ArgBorrow, ArgCallback}, false, nil, false),
		// flag
		mk("flag", "Parse", nil, false, nil, false),
		mk("flag", "Parsed", nil, false, []RetMode{RetData}, false),
		mk("flag", "NArg", nil, false, []RetMode{RetData}, false),
		mk("flag", "Arg", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("flag", "Args", nil, false, []RetMode{RetFreshHandle}, false),
		mk("flag", "String", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("flag", "Int", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("flag", "Bool", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetFreshHandle}, false),
		// time
		mk("time", "Now", nil, false, []RetMode{RetData}, false),
		mk("time", "Since", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Until", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Sleep", []ArgMode{ArgData}, false, nil, false),
		mk("time", "After", []ArgMode{ArgData}, false, []RetMode{RetFreshChannel}, false),
		mk("time", "NewTicker", []ArgMode{ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("time", "Ticker.Stop", []ArgMode{ArgBorrow}, false, nil, false),
		mk("time", "Ticker.Reset", []ArgMode{ArgBorrow, ArgData}, false, nil, false),
		mk("time", "NewTimer", []ArgMode{ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("time", "Timer.Stop", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("time", "Timer.Reset", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("time", "ParseDuration", []ArgMode{ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("time", "Time.Unix", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.UnixMilli", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.UnixNano", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.Format", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.Add", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.Sub", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.Before", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.After", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.Equal", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Time.UTC", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Duration.Milliseconds", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Duration.Microseconds", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Duration.Nanoseconds", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Duration.Seconds", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("time", "Duration.String", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		// context
		mk("context", "Background", nil, false, []RetMode{RetFreshShared}, false),
		mk("context", "TODO", nil, false, []RetMode{RetFreshShared}, false),
		mk("context", "WithCancel", []ArgMode{ArgShared}, false, []RetMode{RetFreshShared, RetFreshHandle}, false),
		mk("context", "WithTimeout", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetFreshShared, RetFreshHandle}, false),
		mk("context", "WithDeadline", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetFreshShared, RetFreshHandle}, false),
		mk("context", "CancelFunc.Call", []ArgMode{ArgBorrow}, false, nil, false),
		mk("context", "Context.Err", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("context", "Context.Done", []ArgMode{ArgShared}, false, []RetMode{RetFreshChannel}, false),
		// sync & sync/atomic
		mk("sync", "WaitGroup.Add", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("sync", "WaitGroup.Done", []ArgMode{ArgShared}, false, nil, false),
		mk("sync", "WaitGroup.Wait", []ArgMode{ArgShared}, false, nil, false),
		mk("sync/atomic", "Int64.Load", []ArgMode{ArgShared}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Int64.Store", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("sync/atomic", "Int64.Add", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Int64.Swap", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Int64.CompareAndSwap", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint64.Load", []ArgMode{ArgShared}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint64.Store", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("sync/atomic", "Uint64.Add", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint64.Swap", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint64.CompareAndSwap", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Int32.Load", []ArgMode{ArgShared}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Int32.Store", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("sync/atomic", "Int32.Add", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Int32.Swap", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Int32.CompareAndSwap", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint32.Load", []ArgMode{ArgShared}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint32.Store", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("sync/atomic", "Uint32.Add", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint32.Swap", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Uint32.CompareAndSwap", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Bool.Load", []ArgMode{ArgShared}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Bool.Store", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("sync/atomic", "Bool.Swap", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("sync/atomic", "Bool.CompareAndSwap", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetData}, false),
		// os/signal
		mk("os/signal", "NotifyContext", []ArgMode{ArgShared, ArgData}, true, []RetMode{RetFreshShared, RetFreshHandle}, false),
		// encoding/json
		mk("encoding/json", "Marshal", []ArgMode{ArgRead}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("encoding/json", "MarshalIndent", []ArgMode{ArgRead, ArgData, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("encoding/json", "Unmarshal", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetError}, false),
		mk("encoding/json", "Valid", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/json", "NewEncoder", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/json", "NewDecoder", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/json", "Encoder.Encode", []ArgMode{ArgBorrow, ArgRead}, false, []RetMode{RetError}, false),
		mk("encoding/json", "Encoder.SetIndent", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("encoding/json", "Decoder.Decode", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetError}, false),
		mk("encoding/json", "Decoder.DisallowUnknownFields", []ArgMode{ArgBorrow}, false, nil, false),
		mk("encoding/json", "Decoder.More", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		// encoding/hex, encoding/base64, encoding/csv, crypto/sha1, crypto/sha256, crypto/hmac, crypto/rand, hash
		mk("encoding/hex", "EncodeToString", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/hex", "DecodeString", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("encoding/base64", "Encoding.EncodeToString", []ArgMode{ArgShared, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/base64", "Encoding.DecodeString", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("encoding/base64", "Encoding.Encode", []ArgMode{ArgShared, ArgBorrow, ArgBorrow}, false, nil, false),
		mk("encoding/base64", "Encoding.Decode", []ArgMode{ArgShared, ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("encoding/base64", "Encoding.EncodedLen", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("encoding/base64", "Encoding.DecodedLen", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("encoding/csv", "NewReader", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/csv", "Reader.Read", []ArgMode{ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("encoding/csv", "NewWriter", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("encoding/csv", "Writer.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetError}, false),
		mk("encoding/csv", "Writer.Flush", []ArgMode{ArgBorrow}, false, nil, false),
		mk("encoding/csv", "Writer.Error", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("crypto/sha1", "Sum", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("crypto/sha1", "New", nil, false, []RetMode{RetFreshHandle}, false),
		mk("crypto/sha256", "Sum256", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("crypto/sha256", "New", nil, false, []RetMode{RetFreshHandle}, false),
		mk("crypto/hmac", "Equal", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("crypto/rand", "Read", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("hash", "Hash.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("hash", "Hash.Sum", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("hash", "Hash.Reset", []ArgMode{ArgBorrow}, false, nil, false),
		mk("hash", "Hash.Size", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("hash", "Hash.BlockSize", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		// sort
		mk("sort", "Ints", []ArgMode{ArgBorrow}, false, nil, false),
		mk("sort", "Strings", []ArgMode{ArgBorrow}, false, nil, false),
		mk("sort", "Float64s", []ArgMode{ArgBorrow}, false, nil, false),
		mk("sort", "IntsAreSorted", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("sort", "StringsAreSorted", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("sort", "SearchInts", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("sort", "SearchStrings", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		// regexp
		mk("regexp", "Compile", []ArgMode{ArgData}, false, []RetMode{RetFallibleShared, RetError}, false),
		mk("regexp", "Regexp.MatchString", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("regexp", "Regexp.FindString", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetData}, false),
		mk("regexp", "Regexp.FindAllString", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("regexp", "Regexp.ReplaceAllString", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetData}, false),
		// os
		mk("os", "Getenv", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("os", "LookupEnv", []ArgMode{ArgData}, false, []RetMode{RetData, RetData}, false),
		mk("os", "Setenv", []ArgMode{ArgData, ArgData}, false, []RetMode{RetError}, false),
		mk("os", "Getwd", nil, false, []RetMode{RetData, RetError}, false),
		mk("os", "ReadFile", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "WriteFile", []ArgMode{ArgData, ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("os", "Open", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "OpenFile", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "Create", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "CreateTemp", []ArgMode{ArgData, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "MkdirTemp", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("os", "Rename", []ArgMode{ArgData, ArgData}, false, []RetMode{RetError}, false),
		mk("os", "Remove", []ArgMode{ArgData}, false, []RetMode{RetError}, false),
		mk("os", "RemoveAll", []ArgMode{ArgData}, false, []RetMode{RetError}, false),
		mk("os", "MkdirAll", []ArgMode{ArgData, ArgData}, false, []RetMode{RetError}, false),
		mk("os", "Stat", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "File.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("os", "File.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.ReadAt", []ArgMode{ArgBorrow, ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.WriteAt", []ArgMode{ArgBorrow, ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.Seek", []ArgMode{ArgBorrow, ArgData, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.Sync", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("os", "File.Truncate", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("os", "File.Stat", []ArgMode{ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "File.Readdirnames", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "File.Name", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("os", "Exit", []ArgMode{ArgData}, false, nil, false),
		// io/fs & path/filepath
		mk("io/fs", "FileInfo.Name", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "FileInfo.Size", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "FileInfo.Mode", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "FileInfo.ModTime", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "FileInfo.IsDir", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "DirEntry.Name", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "DirEntry.IsDir", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "DirEntry.Type", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("io/fs", "DirEntry.Info", []ArgMode{ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("path/filepath", "WalkDir", []ArgMode{ArgData, ArgCallback}, false, []RetMode{RetError}, false),
		mk("path/filepath", "Glob", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		// io
		mk("io", "ReadAll", []ArgMode{ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("io", "ReadFull", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("io", "WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("io", "Copy", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("io", "CopyN", []ArgMode{ArgBorrow, ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("io", "LimitReader", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("io", "NopCloser", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("io", "Reader.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("io", "Writer.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("io", "ReadCloser.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("io", "Closer.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("io", "ReadCloser.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		// net
		mk("net", "Listen", []ArgMode{ArgData, ArgData}, false, []RetMode{RetFallibleShared, RetError}, false),
		mk("net", "Dial", []ArgMode{ArgData, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net", "DialTimeout", []ArgMode{ArgData, ArgData, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net", "Dialer.DialContext", []ArgMode{ArgShared, ArgShared, ArgData, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net", "SplitHostPort", []ArgMode{ArgData}, false, []RetMode{RetData, RetData, RetError}, false),
		mk("net", "JoinHostPort", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData}, false),
		mk("net", "Listener.Accept", []ArgMode{ArgShared}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net", "Listener.Close", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("net", "Listener.Addr", []ArgMode{ArgShared}, false, []RetMode{RetData}, false),
		mk("net", "Conn.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("net", "Conn.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("net", "Conn.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("net", "Conn.LocalAddr", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("net", "Conn.RemoteAddr", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("net", "Conn.SetDeadline", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("net", "Conn.SetReadDeadline", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("net", "Conn.SetWriteDeadline", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("net", "Addr.Network", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("net", "Addr.String", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		// crypto/tls & crypto/x509
		mk("crypto/x509", "NewCertPool", nil, false, []RetMode{RetFreshHandle}, false),
		mk("crypto/x509", "SystemCertPool", nil, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("crypto/x509", "CertPool.AppendCertsFromPEM", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("crypto/tls", "LoadX509KeyPair", []ArgMode{ArgData, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("crypto/tls", "X509KeyPair", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("crypto/tls", "Listen", []ArgMode{ArgData, ArgData, ArgShared}, false, []RetMode{RetFallibleShared, RetError}, false),
		mk("crypto/tls", "NewListener", []ArgMode{ArgShared, ArgShared}, false, []RetMode{RetFreshShared}, false),
		mk("crypto/tls", "Dial", []ArgMode{ArgData, ArgData, ArgShared}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("crypto/tls", "Server", []ArgMode{ArgMove, ArgShared}, false, []RetMode{RetFreshHandle}, false),
		mk("crypto/tls", "Client", []ArgMode{ArgMove, ArgShared}, false, []RetMode{RetFreshHandle}, false),
		mk("crypto/tls", "Config.Clone", []ArgMode{ArgShared}, false, []RetMode{RetFreshShared}, false),
		mk("crypto/tls", "Conn.Handshake", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("crypto/tls", "Conn.HandshakeContext", []ArgMode{ArgBorrow, ArgShared}, false, []RetMode{RetError}, false),
		mk("crypto/tls", "Conn.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("crypto/tls", "Conn.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("crypto/tls", "Conn.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("crypto/tls", "Conn.SetDeadline", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("crypto/tls", "Conn.SetReadDeadline", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("crypto/tls", "Conn.SetWriteDeadline", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("crypto/tls", "Conn.LocalAddr", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("crypto/tls", "Conn.RemoteAddr", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		// net/http
		mk("net/http", "NewServeMux", nil, false, []RetMode{RetFreshShared}, false),
		mk("net/http", "ServeMux.Handle", []ArgMode{ArgShared, ArgData, ArgShared}, false, nil, false),
		mk("net/http", "ServeMux.HandleFunc", []ArgMode{ArgShared, ArgData, ArgCallback}, false, nil, false),
		mk("net/http", "ServeMux.ServeHTTP", []ArgMode{ArgShared, ArgBorrow, ArgBorrow}, false, nil, false),
		mk("net/http", "Handler.ServeHTTP", []ArgMode{ArgShared, ArgBorrow, ArgBorrow}, false, nil, false),
		mk("net/http", "HandleFunc", []ArgMode{ArgData, ArgCallback}, false, nil, false),
		mk("net/http", "ListenAndServe", []ArgMode{ArgData, ArgShared}, false, []RetMode{RetError}, false),
		mk("net/http", "Server.ListenAndServe", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("net/http", "Server.ListenAndServeTLS", []ArgMode{ArgShared, ArgData, ArgData}, false, []RetMode{RetError}, false),
		mk("net/http", "Server.Serve", []ArgMode{ArgShared, ArgShared}, false, []RetMode{RetError}, false),
		mk("net/http", "Server.ServeTLS", []ArgMode{ArgShared, ArgShared, ArgData, ArgData}, false, []RetMode{RetError}, false),
		mk("net/http", "Server.Shutdown", []ArgMode{ArgShared, ArgShared}, false, []RetMode{RetError}, false),
		mk("net/http", "Server.Close", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("net/http", "Transport.CloseIdleConnections", []ArgMode{ArgShared}, false, nil, false),
		mk("net/http", "Client.CloseIdleConnections", []ArgMode{ArgShared}, false, nil, false),
		mk("net/http", "Error", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/http", "StatusText", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("net/http", "Get", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "NewRequest", []ArgMode{ArgData, ArgData, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "NewRequestWithContext", []ArgMode{ArgShared, ArgData, ArgData, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "MaxBytesReader", []ArgMode{ArgBorrow, ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("net/http", "ReadRequest", []ArgMode{ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "ReadResponse", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "Client.Do", []ArgMode{ArgShared, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "Client.Get", []ArgMode{ArgShared, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "Client.Post", []ArgMode{ArgShared, ArgData, ArgData, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "ResponseWriter.Header", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("net/http", "ResponseWriter.WriteHeader", []ArgMode{ArgBorrow, ArgData}, false, nil, false),
		mk("net/http", "ResponseWriter.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("net/http", "Response.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetError}, false),
		mk("net/http", "Header.Set", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/http", "Header.Add", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/http", "Header.Get", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("net/http", "Header.Values", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("net/http", "Header.Del", []ArgMode{ArgBorrow, ArgData}, false, nil, false),
		mk("net/http", "Header.Clone", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("net/http", "Request.Context", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshShared}, false),
		mk("net/http", "Request.WithContext", []ArgMode{ArgBorrow, ArgShared}, false, []RetMode{RetFreshHandle}, false),
		mk("net/http", "Request.Clone", []ArgMode{ArgBorrow, ArgShared}, false, []RetMode{RetFreshHandle}, false),
		mk("net/http", "Request.PathValue", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("net/http", "Request.FormValue", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("net/http", "Request.BasicAuth", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetData, RetData}, false),
		// net/url
		mk("net/url", "Parse", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/url", "URL.Query", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("net/url", "URL.String", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("net/url", "Values.Get", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("net/url", "Values.Has", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("net/url", "Values.Set", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/url", "Values.Add", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/url", "Values.Del", []ArgMode{ArgBorrow, ArgData}, false, nil, false),
		mk("net/url", "Values.Encode", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		// database/sql
		mk("database/sql", "Open", []ArgMode{ArgData, ArgData}, false, []RetMode{RetFallibleShared, RetError}, false),
		mk("database/sql", "DB.Ping", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("database/sql", "DB.PingContext", []ArgMode{ArgShared, ArgShared}, false, []RetMode{RetError}, false),
		mk("database/sql", "DB.Close", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("database/sql", "DB.SetMaxOpenConns", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("database/sql", "DB.SetMaxIdleConns", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("database/sql", "DB.SetConnMaxLifetime", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("database/sql", "DB.Begin", []ArgMode{ArgShared}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "DB.Exec", []ArgMode{ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "DB.ExecContext", []ArgMode{ArgShared, ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "DB.Query", []ArgMode{ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "DB.QueryContext", []ArgMode{ArgShared, ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "DB.QueryRow", []ArgMode{ArgShared, ArgData, ArgData}, true, []RetMode{RetFreshHandle}, false),
		mk("database/sql", "DB.QueryRowContext", []ArgMode{ArgShared, ArgShared, ArgData, ArgData}, true, []RetMode{RetFreshHandle}, false),
		mk("database/sql", "Tx.Commit", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Tx.Rollback", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Tx.Exec", []ArgMode{ArgBorrow, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "Tx.ExecContext", []ArgMode{ArgBorrow, ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "Tx.QueryContext", []ArgMode{ArgBorrow, ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "Tx.QueryRowContext", []ArgMode{ArgBorrow, ArgShared, ArgData, ArgData}, true, []RetMode{RetFreshHandle}, false),
		mk("database/sql", "Rows.Next", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("database/sql", "Rows.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Rows.Err", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Rows.Scan", []ArgMode{ArgBorrow, ArgBorrow}, true, []RetMode{RetError}, false),
		mk("database/sql", "Row.Scan", []ArgMode{ArgBorrow, ArgBorrow}, true, []RetMode{RetError}, false),
		mk("database/sql", "Result.LastInsertId", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("database/sql", "Result.RowsAffected", []ArgMode{ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		// log/slog
		mk("log/slog", "Default", nil, false, []RetMode{RetFreshShared}, false),
		mk("log/slog", "Debug", []ArgMode{ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Info", []ArgMode{ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Warn", []ArgMode{ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Error", []ArgMode{ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Logger.Debug", []ArgMode{ArgShared, ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Logger.Info", []ArgMode{ArgShared, ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Logger.Warn", []ArgMode{ArgShared, ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Logger.Error", []ArgMode{ArgShared, ArgData, ArgData}, true, nil, false),
		mk("log/slog", "Logger.With", []ArgMode{ArgShared, ArgData}, true, []RetMode{RetFreshShared}, false),
	}
	out := make(map[BoundaryKey]Boundary, len(list))
	for _, b := range list {
		out[BoundaryKey{Package: b.Package, Symbol: b.Symbol}] = b
	}
	return out
}
