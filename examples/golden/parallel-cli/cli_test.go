package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestParallelCLIScanAndCobraExecution(t *testing.T) {
	dir := t.TempDir()
	sub := filepath.Join(dir, "nested")
	if err := os.MkdirAll(sub, 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "alpha.txt"), []byte(strings.Repeat("alpha-", 32)), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sub, "beta.txt"), []byte(strings.Repeat("beta-", 64)), 0600); err != nil {
		t.Fatal(err)
	}

	lines, err := ScanDirectory(dir, 4)
	if err != nil {
		t.Fatal(err)
	}
	if len(lines) != 2 {
		t.Fatalf("expected 2 digested files, got %d: %v", len(lines), lines)
	}
	if !strings.Contains(lines[0], "alpha.txt") || !strings.Contains(lines[1], "beta.txt") {
		t.Fatalf("unexpected digest lines: %v", lines)
	}

	// Execute end-to-end through Cobra CLI.
	cmd := BuildCLI()
	cmd.SetArgs([]string{"scan", dir})
	if err := cmd.Execute(); err != nil {
		t.Fatalf("cobra Execute failed: %v", err)
	}
}
