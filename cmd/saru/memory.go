package main

import (
	"runtime"
	"runtime/debug"
	"runtime/metrics"
)

// plenty is the memory that the toolchain takes without a second thought.
const plenty = 1 << 30

// thrift says when memory is collected. The toolchain makes much garbage and
// lives for a short time, so it is collected seldom while there is little of it,
// and sooner after that, so that a machine that does other work as well does not
// run out of memory. What a large module holds may itself be more than plenty, and
// a limit near that is spent on collecting nothing, so the limit moves along.
func thrift() {
	debug.SetGCPercent(400)
	debug.SetMemoryLimit(plenty)
	held := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	type round struct{ _ [16]byte }
	var after func(*round)
	after = func(*round) {
		metrics.Read(held)
		live := int64(held[0].Value.Uint64())
		debug.SetMemoryLimit(max(plenty, live+live/2))
		runtime.SetFinalizer(new(round), after) // which the next collection finds
	}
	after(nil)
}
