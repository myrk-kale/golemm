package main

type Result[T any] struct {
	Value T
	OK    bool
}

type WorkerPool[In any, Out any] struct {
	Workers int
}

func NewWorkerPool[In any, Out any](workers int) WorkerPool[In, Out] {
	if workers < 1 {
		workers = 1
	}
	return WorkerPool[In, Out]{Workers: workers}
}

func FilterOK[T any](items []Result[T]) []T {
	out := make([]T, 0, 16)
	for i := 0; i < len(items); i++ {
		if items[i].OK {
			out = append(out, items[i].Value)
		}
	}
	return out
}
