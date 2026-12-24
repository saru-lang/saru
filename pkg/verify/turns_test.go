package verify

import (
	"sync"
	"sync/atomic"
	"testing"
)

func TestChecksShareTheTurns(t *testing.T) {
	var busy, most atomic.Int64
	var started, done sync.WaitGroup
	leave := make(chan struct{})
	started.Add(cap(turns))
	for range 10 * cap(turns) {
		done.Go(func() {
			InTurn(func() {
				n := busy.Add(1)
				defer busy.Add(-1)
				for old := most.Load(); n > old && !most.CompareAndSwap(old, n); old = most.Load() {
				}
				select {
				case <-leave:
				default:
					started.Done()
					<-leave
				}
			})
		})
	}
	started.Wait()
	close(leave)
	done.Wait()
	if got := int(most.Load()); got != cap(turns) {
		t.Errorf("%d at once, want %d", got, cap(turns))
	}
}
