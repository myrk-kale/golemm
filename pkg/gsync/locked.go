// Package gsync provides data-bound synchronization primitives audited for golemm.
//
// Locked[T] binds a mutex directly to the state it protects (similar to Rust's
// Mutex<T>). Under golemm/0.5:
//   - NewLocked[T](val) takes unique ownership of val (ArgMove), preventing
//     aliased access outside the lock.
//   - *Locked[T] is an OpaqueShared handle safe to share across goroutines.
//   - With, WithErr, WithResult, and WithResultErr execute a verified callback
//     or pure/shared closure while holding the mutex, passing a borrowed *T
//     that cannot escape or be moved out of the critical section.
//   - WithResult and WithResultErr require the return type R to be pure data
//     (Role 0), ensuring no mutable references leak past unlock.
package gsync

import "sync"

// Locked owns a value of type T and guards all access with an internal mutex.
type Locked[T any] struct {
	mu  sync.Mutex
	val T
}

// NewLocked takes ownership of val and wraps it in a shared Locked container.
func NewLocked[T any](val T) *Locked[T] {
	return &Locked[T]{val: val}
}

// With acquires the lock, invokes fn with a pointer to the guarded value, and
// releases the lock when fn returns (including on panic).
func (l *Locked[T]) With(fn func(*T)) {
	l.mu.Lock()
	defer l.mu.Unlock()
	fn(&l.val)
}

// WithErr acquires the lock, invokes fn with a pointer to the guarded value,
// and returns the error produced by fn.
func (l *Locked[T]) WithErr(fn func(*T) error) error {
	l.mu.Lock()
	defer l.mu.Unlock()
	return fn(&l.val)
}

// WithResult acquires the lock, invokes fn with a pointer to the guarded value,
// and returns a pure-data result R.
func WithResult[T any, R any](l *Locked[T], fn func(*T) R) R {
	l.mu.Lock()
	defer l.mu.Unlock()
	return fn(&l.val)
}

// WithResultErr acquires the lock, invokes fn with a pointer to the guarded
// value, and returns a pure-data result R and an error.
func WithResultErr[T any, R any](l *Locked[T], fn func(*T) (R, error)) (R, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return fn(&l.val)
}
