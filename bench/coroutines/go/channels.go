package main

import "sync"

func pingPong(n, _ int) (sum int) {
	out, back := make(chan int), make(chan int)
	go func() {
		for b := range out {
			back <- b
		}
	}()
	for i := range n {
		out <- i % 1000
		sum = (sum + <-back) % 1000003
	}
	close(out)
	return
}

func produce(out chan<- int, n int) {
	for i := range n {
		out <- i % 1000
	}
}

func total(in <-chan int) (sum int) {
	for x := range in {
		sum = (sum + x) % 1000003
	}
	return
}

func flow(n, space int) int {
	c := make(chan int, space)
	go func() { produce(c, n); close(c) }()
	return total(c)
}

func gather(n, coroutines int) int {
	c := make(chan int)
	var g sync.WaitGroup
	for range coroutines {
		g.Go(func() { produce(c, n) })
	}
	go func() { g.Wait(); close(c) }()
	return total(c)
}

func pipe(n, stages int) int {
	from := make(chan int)
	go func(c chan int) { produce(c, n); close(c) }(from)
	for range stages {
		out := make(chan int)
		go func(in, out chan int) {
			for x := range in {
				out <- x
			}
			close(out)
		}(from, out)
		from = out
	}
	return total(from)
}

func work(x int) int {
	for i := range 1000 {
		x = (x*31 + i) % 1000003
	}
	return x
}

func pool(n, workers int) int {
	jobs, results := make(chan int, 16), make(chan int, 16)
	go func() { produce(jobs, n); close(jobs) }()
	var g sync.WaitGroup
	for range workers {
		g.Go(func() {
			for j := range jobs {
				results <- work(j)
			}
		})
	}
	go func() { g.Wait(); close(results) }()
	return total(results)
}
