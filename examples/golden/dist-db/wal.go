package main

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"os"
)

type LogEntry struct {
	Index uint64 `json:"index"`
	Term  uint64 `json:"term"`
	Key   string `json:"key"`
	Value string `json:"value"`
}

const (
	walMagic       uint32 = 0x4757414C
	walHeaderBytes int    = 28
	walHashBytes   int    = 32
)

func putUint32At(buf []byte, off int, v uint32) {
	raw := make([]byte, 4)
	binary.BigEndian.PutUint32(raw, v)
	for i := 0; i < len(raw); i++ {
		pos := off + i
		if 0 <= pos && pos < len(buf) {
			buf[pos] = raw[i]
		}
	}
}

func putUint64At(buf []byte, off int, v uint64) {
	raw := make([]byte, 8)
	binary.BigEndian.PutUint64(raw, v)
	for i := 0; i < len(raw); i++ {
		pos := off + i
		if 0 <= pos && pos < len(buf) {
			buf[pos] = raw[i]
		}
	}
}

func readUint32At(buf []byte, off int) uint32 {
	raw := make([]byte, 4)
	for i := 0; i < len(raw); i++ {
		pos := off + i
		if 0 <= pos && pos < len(buf) {
			raw[i] = buf[pos]
		}
	}
	return binary.BigEndian.Uint32(raw)
}

func readUint64At(buf []byte, off int) uint64 {
	raw := make([]byte, 8)
	for i := 0; i < len(raw); i++ {
		pos := off + i
		if 0 <= pos && pos < len(buf) {
			raw[i] = buf[pos]
		}
	}
	return binary.BigEndian.Uint64(raw)
}

func encodeWALRecord(e LogEntry) []byte {
	keyBytes := []byte(e.Key)
	valBytes := []byte(e.Value)
	bodyLen := walHeaderBytes + len(keyBytes) + len(valBytes)
	body := make([]byte, 0, 64)
	for i := 0; i < walHeaderBytes; i++ {
		body = append(body, 0)
	}
	putUint32At(body, 0, walMagic)
	putUint64At(body, 4, e.Index)
	putUint64At(body, 12, e.Term)
	putUint32At(body, 20, uint32(len(keyBytes)))
	putUint32At(body, 24, uint32(len(valBytes)))
	for i := 0; i < len(keyBytes); i++ {
		body = append(body, keyBytes[i])
	}
	for i := 0; i < len(valBytes); i++ {
		body = append(body, valBytes[i])
	}
	sum := sha256.Sum256(body)
	if len(body) != bodyLen {
		return body
	}
	for i := 0; i < len(sum); i++ {
		body = append(body, sum[i])
	}
	return body
}

func AppendWAL(path string, e LogEntry) error {
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0600)
	if err != nil {
		return err
	}
	defer f.Close()
	rec := encodeWALRecord(e)
	if _, writeErr := f.Write(rec); writeErr != nil {
		return writeErr
	}
	return f.Sync()
}

func RecoverWAL(path string) ([]LogEntry, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return make([]LogEntry, 0), nil
		}
		return make([]LogEntry, 0), err
	}
	out := make([]LogEntry, 0, 16)
	off := 0
	for off+walHeaderBytes+walHashBytes <= len(raw) {
		magic := readUint32At(raw, off)
		if magic != walMagic {
			return make([]LogEntry, 0), errors.New("corrupted WAL magic")
		}
		idx := readUint64At(raw, off+4)
		term := readUint64At(raw, off+12)
		kLen := int(readUint32At(raw, off+20))
		vLen := int(readUint32At(raw, off+24))
		bodyLen := walHeaderBytes + kLen + vLen
		if kLen < 0 || vLen < 0 || off+bodyLen+walHashBytes > len(raw) {
			return make([]LogEntry, 0), errors.New("truncated WAL record")
		}
		body := make([]byte, 0, 64)
		for i := 0; i < bodyLen; i++ {
			pos := off + i
			if 0 <= pos && pos < len(raw) {
				body = append(body, raw[pos])
			}
		}
		sum := sha256.Sum256(body)
		for i := 0; i < len(sum); i++ {
			pos := off + bodyLen + i
			if 0 <= pos && pos < len(raw) {
				if raw[pos] != sum[i] {
					return make([]LogEntry, 0), errors.New("WAL checksum mismatch")
				}
			}
		}
		kBuf := make([]byte, 0, 32)
		for i := 0; i < kLen; i++ {
			pos := off + walHeaderBytes + i
			if 0 <= pos && pos < len(raw) {
				kBuf = append(kBuf, raw[pos])
			}
		}
		vBuf := make([]byte, 0, 32)
		for i := 0; i < vLen; i++ {
			pos := off + walHeaderBytes + kLen + i
			if 0 <= pos && pos < len(raw) {
				vBuf = append(vBuf, raw[pos])
			}
		}
		kStr := string(kBuf)
		vStr := string(vBuf)
		out = append(out, LogEntry{
			Index: idx,
			Term:  term,
			Key:   kStr,
			Value: vStr,
		})
		off = off + bodyLen + walHashBytes
	}
	if off != len(raw) {
		return make([]LogEntry, 0), errors.New("trailing partial bytes in WAL")
	}
	return out, nil
}
