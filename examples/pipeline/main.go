package main

type Result struct {
	total int
}

func sum(seed int, out chan Result) {
	p := new(int)
	values := make([]int, 0)
	values = append(values, seed)
	values = append(values, seed+1)
	for i := 0; i < len(values); i++ {
		*p = *p + values[i]
	}
	out <- Result{total: *p}
}

func main() {
	out := make(chan Result, 2)
	go sum(4, out)
	go sum(9, out)
	first := <-out
	second := <-out
	totals := make(map[int]int)
	totals[0] = first.total + second.total
}
