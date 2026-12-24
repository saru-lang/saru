// Command goroutines does what the programs in bench/tasks do.
package main

import (
	"fmt"
	"os"
	"strconv"
	"time"
)

//go:noinline
func small(x int) int { return x%1000*3 + 1 }

func start(f func() int) chan int {
	c := make(chan int, 1)
	go func() { c <- f() }()
	return c
}

func single(n int) (sum int) {
	for i := range n {
		sum = (sum + <-start(func() int { return small(i) })) % 1000003
	}
	return sum
}

func many(n int) (sum int) {
	cs := make([]chan int, n)
	for i := range n {
		cs[i] = start(func() int { return small(i) })
	}
	for _, c := range cs {
		sum = (sum + <-c) % 1000003
	}
	return sum
}

func tree(n int) int {
	if n < 2 {
		return 1
	}
	a := start(func() int { return tree(n - 1) })
	b := tree(n - 2)
	return (<-a + b) % 1000003
}

func chain(n int) int {
	if n <= 0 {
		return 0
	}
	return (<-start(func() int { return chain(n - 1) }) + 1) % 1000003
}

func naps(n int) (sum int) {
	cs := make([]chan int, n)
	for i := range n {
		cs[i] = start(func() int { time.Sleep(500 * time.Millisecond); return small(i) })
	}
	for _, c := range cs {
		sum = (sum + <-c) % 1000003
	}
	return sum
}

func main() {
	var n [2]int
	for i, a := range os.Args[2:] {
		n[i], _ = strconv.Atoi(a)
	}
	if f := map[string]func(int) int{"single": single, "many": many, "tree": tree, "chain": chain, "naps": naps}[os.Args[1]]; f != nil {
		fmt.Println(f(n[0]))
		return
	}
	fmt.Println(map[string]func(int, int) int{"pingPong": pingPong, "flow": flow, "gather": gather, "pipe": pipe, "pool": pool}[os.Args[1]](n[0], n[1]))
}
