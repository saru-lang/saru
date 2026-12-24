package verify

import "runtime"

// turns is how much of the work of all checks of the process may go on at once.
// GOMAXPROCS sets it. The other half of the processors is for the collector of
// garbage and for whoever else uses the machine.
var turns = make(chan struct{}, max(1, runtime.GOMAXPROCS(0)/2))

// InTurn does work that keeps a processor busy, once fewer than that many
// others are at it. Work must not ask for a turn itself.
func InTurn(work func()) {
	turns <- struct{}{}
	defer func() { <-turns }()
	work()
}
