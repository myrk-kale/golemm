package verifiedlib

import (
	"strings"
	"testing"
)

func TestHashAndMeasureGzip(t *testing.T) {
	raw := []byte(strings.Repeat("golemm-verified-library-payload-", 16))
	d, err := HashAndMeasureGzip("sample.txt", raw)
	if err != nil {
		t.Fatal(err)
	}
	if d.Size != int64(len(raw)) || d.CompressedBytes <= 0 || len(d.SHA256Hex) != 64 {
		t.Fatalf("unexpected digest: %+v", d)
	}
	if ratio := d.RatioPermille(); ratio <= 0 || ratio >= 1000 {
		t.Fatalf("expected compressed ratio < 1000, got %d", ratio)
	}
	line := FormatDigestLine(d)
	if !strings.Contains(line, "sample.txt") {
		t.Fatalf("unexpected line: %q", line)
	}
}
