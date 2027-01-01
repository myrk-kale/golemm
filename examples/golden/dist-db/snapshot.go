package main

import (
	"compress/gzip"
	"encoding/json"
	"io"
	"os"
	"strings"
)

type SnapshotMeta struct {
	LastIncludedIndex uint64 `json:"last_included_index"`
	LastIncludedTerm  uint64 `json:"last_included_term"`
}

type SnapshotData struct {
	LastIncludedIndex uint64            `json:"last_included_index"`
	LastIncludedTerm  uint64            `json:"last_included_term"`
	KV                map[string]string `json:"kv"`
}

func sliceElem(parts []string, idx int) string {
	if 0 <= idx && idx < len(parts) {
		return parts[idx]
	}
	return ""
}

// WriteSnapshotAtomic writes a gzipped snapshot (JSON metadata header + KV entries) to path.tmp, fsyncs, and renames atomically.
func WriteSnapshotAtomic(path string, snap SnapshotData) error {
	metaBytes, err := json.Marshal(SnapshotMeta{
		LastIncludedIndex: snap.LastIncludedIndex,
		LastIncludedTerm:  snap.LastIncludedTerm,
	})
	if err != nil {
		return err
	}
	metaStr := string(metaBytes)
	buf := metaStr + "\n"
	kv := snap.KV
	for k, v := range kv {
		buf = buf + k + "\t" + v + "\n"
	}
	payload := []byte(buf)
	tmpPath := path + ".tmp"
	f, err := os.OpenFile(tmpPath, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, 0600)
	if err != nil {
		return err
	}
	gz := gzip.NewWriter(f)
	if _, writeErr := gz.Write(payload); writeErr != nil {
		gz.Close()
		f.Close()
		return writeErr
	}
	if closeErr := gz.Close(); closeErr != nil {
		f.Close()
		return closeErr
	}
	if syncErr := f.Sync(); syncErr != nil {
		f.Close()
		return syncErr
	}
	if fCloseErr := f.Close(); fCloseErr != nil {
		return fCloseErr
	}
	return os.Rename(tmpPath, path)
}

func ReadSnapshot(path string) (SnapshotData, error) {
	empty := SnapshotData{KV: make(map[string]string)}
	f, err := os.Open(path)
	if err != nil {
		return empty, err
	}
	defer f.Close()
	gz, err := gzip.NewReader(f)
	if err != nil {
		return empty, err
	}
	defer gz.Close()
	raw, err := io.ReadAll(gz)
	if err != nil {
		return empty, err
	}
	rawStr := string(raw)
	lines := strings.Split(rawStr, "\n")
	if len(lines) == 0 {
		return empty, nil
	}
	meta := new(SnapshotMeta)
	metaLineBytes := []byte(sliceElem(lines, 0))
	if unmarshalErr := json.Unmarshal(metaLineBytes, meta); unmarshalErr != nil {
		return empty, unmarshalErr
	}
	kv := make(map[string]string, 16)
	for i := 1; i < len(lines); i++ {
		if 0 <= i && i < len(lines) {
			line := lines[i]
			if line == "" {
				continue
			}
			parts := strings.SplitN(line, "\t", 2)
			if len(parts) == 2 {
				kv[sliceElem(parts, 0)] = sliceElem(parts, 1)
			}
		}
	}
	return SnapshotData{
		LastIncludedIndex: meta.LastIncludedIndex,
		LastIncludedTerm:  meta.LastIncludedTerm,
		KV:                kv,
	}, nil
}
