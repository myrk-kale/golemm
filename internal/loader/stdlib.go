package loader

import "go/types"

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
	Package string
	Name    string
	Pointer bool `json:",omitempty"`
	Mode    OpaqueMode
	Source  string `json:",omitempty"`
}

func OpaqueTag(k OpaqueKey) int {
	p := ""
	if k.Pointer {
		p = "*"
	}
	return 1000000 + BoundaryID(k.Package, p+k.Name)%100000000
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
	key := OpaqueKey{
		Package: named.Obj().Pkg().Path(),
		Name:    named.Obj().Name(),
		Pointer: ptr,
	}
	ot, ok := p.OpaqueTypes[key]
	return ot, key, ok
}

func StdlibOpaqueTypes() map[OpaqueKey]OpaqueType {
	specs := []OpaqueType{
		// Pure immutable value types
		{Package: "time", Name: "Time", Mode: OpaqueValue},
		{Package: "time", Name: "Duration", Mode: OpaqueValue},
		{Package: "io/fs", Name: "FileMode", Mode: OpaqueValue},
		{Package: "net/netip", Name: "Addr", Mode: OpaqueValue},
		{Package: "net/netip", Name: "AddrPort", Mode: OpaqueValue},
		// Thread-safe shared handles
		{Package: "context", Name: "Context", Mode: OpaqueShared},
		{Package: "net/http", Name: "ServeMux", Pointer: true, Mode: OpaqueShared},
		{Package: "net/http", Name: "Client", Pointer: true, Mode: OpaqueShared},
		{Package: "net/http", Name: "Server", Pointer: true, Mode: OpaqueShared},
		{Package: "database/sql", Name: "DB", Pointer: true, Mode: OpaqueShared},
		{Package: "log/slog", Name: "Logger", Pointer: true, Mode: OpaqueShared},
		{Package: "regexp", Name: "Regexp", Pointer: true, Mode: OpaqueShared},
		// Thread-confined handles
		{Package: "net/http", Name: "ResponseWriter", Mode: OpaqueConfined},
		{Package: "net/http", Name: "Request", Pointer: true, Mode: OpaqueConfined},
		{Package: "net/http", Name: "Header", Mode: OpaqueConfined},
		{Package: "net/http", Name: "Response", Pointer: true, Mode: OpaqueConfined},
		{Package: "database/sql", Name: "Tx", Pointer: true, Mode: OpaqueConfined},
		{Package: "database/sql", Name: "Rows", Pointer: true, Mode: OpaqueConfined},
		{Package: "database/sql", Name: "Row", Pointer: true, Mode: OpaqueConfined},
		{Package: "os", Name: "File", Pointer: true, Mode: OpaqueConfined},
		{Package: "io/fs", Name: "FileInfo", Mode: OpaqueConfined},
		{Package: "bytes", Name: "Buffer", Pointer: true, Mode: OpaqueConfined},
		{Package: "strings", Name: "Builder", Pointer: true, Mode: OpaqueConfined},
		{Package: "bufio", Name: "Scanner", Pointer: true, Mode: OpaqueConfined},
		{Package: "bufio", Name: "Reader", Pointer: true, Mode: OpaqueConfined},
		{Package: "bufio", Name: "Writer", Pointer: true, Mode: OpaqueConfined},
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
		mk("strings", "Builder.WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("strings", "Builder.WriteByte", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetError}, false),
		mk("strings", "Builder.String", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("strings", "Builder.Len", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("strings", "Builder.Reset", []ArgMode{ArgBorrow}, false, nil, false),
		// bytes
		mk("bytes", "Equal", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Contains", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "HasPrefix", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "HasSuffix", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Index", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "TrimSpace", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "NewBuffer", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "NewBufferString", []ArgMode{ArgData}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "Buffer.WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("bytes", "Buffer.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("bytes", "Buffer.String", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Buffer.Bytes", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bytes", "Buffer.Len", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bytes", "Buffer.Reset", []ArgMode{ArgBorrow}, false, nil, false),
		// bufio
		mk("bufio", "NewScanner", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "Scanner.Scan", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bufio", "Scanner.Text", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("bufio", "Scanner.Bytes", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("bufio", "Scanner.Err", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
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
		mk("context", "Context.Err", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		// encoding/json
		mk("encoding/json", "Marshal", []ArgMode{ArgRead}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("encoding/json", "MarshalIndent", []ArgMode{ArgRead, ArgData, ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("encoding/json", "Unmarshal", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetError}, false),
		mk("encoding/json", "Valid", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		// encoding/hex & crypto/sha256
		mk("encoding/hex", "EncodeToString", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("encoding/hex", "DecodeString", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("crypto/sha256", "Sum256", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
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
		mk("os", "Create", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "Remove", []ArgMode{ArgData}, false, []RetMode{RetError}, false),
		mk("os", "RemoveAll", []ArgMode{ArgData}, false, []RetMode{RetError}, false),
		mk("os", "MkdirAll", []ArgMode{ArgData, ArgData}, false, []RetMode{RetError}, false),
		mk("os", "Stat", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("os", "File.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("os", "File.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.Read", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("os", "File.Name", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("os", "Exit", []ArgMode{ArgData}, false, nil, false),
		// io
		mk("io", "ReadAll", []ArgMode{ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("io", "WriteString", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData, RetError}, false),
		mk("io", "Copy", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("io", "Closer.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("io", "ReadCloser.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		// net/http
		mk("net/http", "NewServeMux", nil, false, []RetMode{RetFreshShared}, false),
		mk("net/http", "ServeMux.HandleFunc", []ArgMode{ArgShared, ArgData, ArgCallback}, false, nil, false),
		mk("net/http", "HandleFunc", []ArgMode{ArgData, ArgCallback}, false, nil, false),
		mk("net/http", "ListenAndServe", []ArgMode{ArgData, ArgShared}, false, []RetMode{RetError}, false),
		mk("net/http", "Error", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/http", "StatusText", []ArgMode{ArgData}, false, []RetMode{RetData}, false),
		mk("net/http", "Get", []ArgMode{ArgData}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "NewRequest", []ArgMode{ArgData, ArgData, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "NewRequestWithContext", []ArgMode{ArgShared, ArgData, ArgData, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "Client.Do", []ArgMode{ArgShared, ArgBorrow}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("net/http", "ResponseWriter.Header", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshHandle}, false),
		mk("net/http", "ResponseWriter.WriteHeader", []ArgMode{ArgBorrow, ArgData}, false, nil, false),
		mk("net/http", "ResponseWriter.Write", []ArgMode{ArgBorrow, ArgBorrow}, false, []RetMode{RetData, RetError}, false),
		mk("net/http", "Header.Set", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/http", "Header.Add", []ArgMode{ArgBorrow, ArgData, ArgData}, false, nil, false),
		mk("net/http", "Header.Get", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("net/http", "Header.Del", []ArgMode{ArgBorrow, ArgData}, false, nil, false),
		mk("net/http", "Request.Context", []ArgMode{ArgBorrow}, false, []RetMode{RetFreshShared}, false),
		mk("net/http", "Request.PathValue", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		mk("net/http", "Request.FormValue", []ArgMode{ArgBorrow, ArgData}, false, []RetMode{RetData}, false),
		// database/sql
		mk("database/sql", "Open", []ArgMode{ArgData, ArgData}, false, []RetMode{RetFallibleShared, RetError}, false),
		mk("database/sql", "DB.Ping", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("database/sql", "DB.PingContext", []ArgMode{ArgShared, ArgShared}, false, []RetMode{RetError}, false),
		mk("database/sql", "DB.Close", []ArgMode{ArgShared}, false, []RetMode{RetError}, false),
		mk("database/sql", "DB.SetMaxOpenConns", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("database/sql", "DB.SetMaxIdleConns", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("database/sql", "DB.SetConnMaxLifetime", []ArgMode{ArgShared, ArgData}, false, nil, false),
		mk("database/sql", "DB.Begin", []ArgMode{ArgShared}, false, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "DB.QueryContext", []ArgMode{ArgShared, ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "DB.QueryRowContext", []ArgMode{ArgShared, ArgShared, ArgData, ArgData}, true, []RetMode{RetFreshHandle}, false),
		mk("database/sql", "Tx.Commit", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Tx.Rollback", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Tx.QueryContext", []ArgMode{ArgBorrow, ArgShared, ArgData, ArgData}, true, []RetMode{RetFallibleHandle, RetError}, false),
		mk("database/sql", "Tx.QueryRowContext", []ArgMode{ArgBorrow, ArgShared, ArgData, ArgData}, true, []RetMode{RetFreshHandle}, false),
		mk("database/sql", "Rows.Next", []ArgMode{ArgBorrow}, false, []RetMode{RetData}, false),
		mk("database/sql", "Rows.Close", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Rows.Err", []ArgMode{ArgBorrow}, false, []RetMode{RetError}, false),
		mk("database/sql", "Rows.Scan", []ArgMode{ArgBorrow, ArgBorrow}, true, []RetMode{RetError}, false),
		mk("database/sql", "Row.Scan", []ArgMode{ArgBorrow, ArgBorrow}, true, []RetMode{RetError}, false),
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
	}
	out := make(map[BoundaryKey]Boundary, len(list))
	for _, b := range list {
		out[BoundaryKey{Package: b.Package, Symbol: b.Symbol}] = b
	}
	return out
}
