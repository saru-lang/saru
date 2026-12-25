package main

import "container/heap"

type intHeap []int

func (h intHeap) Len() int           { return len(h) }
func (h intHeap) Less(i, j int) bool { return h[i] < h[j] }
func (h intHeap) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *intHeap) Push(x any)        { *h = append(*h, x.(int)) }
func (h *intHeap) Pop() any {
	old := *h
	n := len(old)
	x := old[n-1]
	*h = old[:n-1]
	return x
}

func heapBench(times int, sec [][]byte) result {
	keys := intsOf(sec[sIntRand])
	us, h := benchLoop(times, func(k int) int {
		off := (k * 1024) % (len(keys) - 1024)
		q := make(intHeap, 0, 1024)
		for i := range 1024 {
			heap.Push(&q, keys[off+i])
		}
		sum := 0
		for q.Len() > 0 {
			sum = (sum + safeMod(heap.Pop(&q).(int))) % mod
		}
		return sum
	})
	return result{us: us, checksum: h}
}
