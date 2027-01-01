package gsync

import (
	"errors"
	"sync"
	"testing"
)

func TestLockedConcurrentAccess(t *testing.T) {
	type state struct {
		count int
		items map[string]int
	}
	l := NewLocked(state{items: make(map[string]int)})

	const workers = 8
	const iters = 100
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func(id int) {
			defer wg.Done()
			for i := 0; i < iters; i++ {
				l.With(func(s *state) {
					s.count++
					s.items["total"]++
				})
			}
		}(w)
	}
	wg.Wait()

	got := WithResult(l, func(s *state) int {
		return s.count + s.items["total"]
	})
	if want := 2 * workers * iters; got != want {
		t.Fatalf("got %d, want %d", got, want)
	}

	errBoom := errors.New("boom")
	if err := l.WithErr(func(s *state) error { return errBoom }); !errors.Is(err, errBoom) {
		t.Fatalf("WithErr got %v, want %v", err, errBoom)
	}

	v, err := WithResultErr(l, func(s *state) (int, error) {
		return s.count, nil
	})
	if err != nil || v != workers*iters {
		t.Fatalf("WithResultErr got (%d, %v), want (%d, nil)", v, err, workers*iters)
	}
}
