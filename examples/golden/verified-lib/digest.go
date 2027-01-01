package verifiedlib

import (
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"fmt"
)

type FileDigest struct {
	Path            string
	Size            int64
	CompressedBytes int64
	SHA256Hex       string
}

func HashAndMeasureGzip(path string, raw []byte) (FileDigest, error) {
	sum := sha256.Sum256(raw)
	hexStr := fmt.Sprintf("%x", sum)
	buf := new(bytes.Buffer)
	gz := gzip.NewWriter(buf)
	if _, err := gz.Write(raw); err != nil {
		gz.Close()
		return FileDigest{}, err
	}
	if err := gz.Close(); err != nil {
		return FileDigest{}, err
	}
	return FileDigest{
		Path:            path,
		Size:            int64(len(raw)),
		CompressedBytes: int64(buf.Len()),
		SHA256Hex:       hexStr,
	}, nil
}

func (d FileDigest) RatioPermille() int64 {
	sz := d.Size
	if sz == 0 {
		return 1000
	}
	return (d.CompressedBytes * 1000) / sz
}

func FormatDigestLine(d FileDigest) string {
	return fmt.Sprintf("%s\t%d\t%d\t%s", d.Path, d.Size, d.CompressedBytes, d.SHA256Hex)
}
