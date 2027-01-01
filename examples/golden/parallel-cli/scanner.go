package main

import (
	"errors"
	"os"
	"path/filepath"
	"slices"
	"sync"

	verifiedlib "example.com/verified-lib"
	"github.com/myrk-kale/golemm/pkg/gsync"
)

type FilePayload struct {
	Path string
	Data []byte
}

type ScanState struct {
	Results []Result[verifiedlib.FileDigest]
	Errors  int
}

func CollectFiles(root string) ([]string, error) {
	dir, err := os.Open(root)
	if err != nil {
		return make([]string, 0), err
	}
	defer dir.Close()
	names, err := dir.Readdirnames(-1)
	if err != nil {
		return make([]string, 0), err
	}
	files := make([]string, 0, 16)
	for i := 0; i < len(names); i++ {
		full := filepath.Join(root, names[i])
		info, statErr := os.Stat(full)
		if statErr != nil {
			return make([]string, 0), statErr
		}
		if info.IsDir() {
			sub, subErr := CollectFiles(full)
			if subErr != nil {
				return make([]string, 0), subErr
			}
			for j := 0; j < len(sub); j++ {
				files = append(files, sub[j])
			}
		} else {
			files = append(files, full)
		}
	}
	slices.Sort(files)
	return files, nil
}

func readFilePayload(path string) (FilePayload, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return FilePayload{Path: path, Data: make([]byte, 0)}, err
	}
	return FilePayload{Path: path, Data: raw}, nil
}

func digestWorker(wg *sync.WaitGroup, jobs <-chan FilePayload, state *gsync.Locked[ScanState]) {
	defer wg.Done()
	for job := range jobs {
		digest, err := verifiedlib.HashAndMeasureGzip(job.Path, job.Data)
		if err != nil {
			state.With(func(s *ScanState) {
				s.Errors = s.Errors + 1
			})
			continue
		}
		res := Result[verifiedlib.FileDigest]{Value: digest, OK: true}
		state.With(func(s *ScanState) {
			results := s.Results
			results = append(results, res)
			s.Results = results
		})
	}
}

func ScanDirectory(root string, workers int) ([]string, error) {
	pool := NewWorkerPool[FilePayload, verifiedlib.FileDigest](workers)
	files, err := CollectFiles(root)
	if err != nil {
		return make([]string, 0), err
	}
	initState := ScanState{
		Results: make([]Result[verifiedlib.FileDigest], 0, 16),
		Errors:  0,
	}
	state := gsync.NewLocked(initState)
	jobs := make(chan FilePayload, 16)
	wg := new(sync.WaitGroup)
	for i := 0; i < pool.Workers; i++ {
		wg.Add(1)
		go digestWorker(wg, jobs, state)
	}
	for i := 0; i < len(files); i++ {
		payload, readErr := readFilePayload(files[i])
		if readErr != nil {
			close(jobs)
			wg.Wait()
			return make([]string, 0), readErr
		}
		jobs <- payload
	}
	close(jobs)
	wg.Wait()

	failed := gsync.WithResult(state, func(s *ScanState) int {
		return s.Errors
	})
	if failed > 0 {
		return make([]string, 0), errors.New("one or more files failed to hash")
	}
	lines := make([]string, 0, 16)
	count := gsync.WithResult(state, func(s *ScanState) int {
		results := s.Results
		return len(results)
	})
	for i := 0; i < count; i++ {
		idx := i
		line := gsync.WithResult(state, func(s *ScanState) string {
			valid := FilterOK[verifiedlib.FileDigest](s.Results)
			if 0 <= idx && idx < len(valid) {
				d := valid[idx]
				return verifiedlib.FormatDigestLine(d)
			}
			return ""
		})
		if line != "" {
			lines = append(lines, line)
		}
	}
	slices.Sort(lines)
	return lines, nil
}
