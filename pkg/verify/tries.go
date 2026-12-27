package verify

import (
	"bytes"
	"sync"
)

// Tries has the proofs that count for tries which follow a check. Which others are kept
// depends on what was checked before, and would let a try find today what it did not find
// yesterday, so a try has to do without them.
type Tries struct {
	lock sync.Mutex
	// used has what the check found or was given, and found what the tries found.
	used  map[ofClaim]bool
	found map[ofClaim][]byte
}

// ofClaim names a claim of a function.
type ofClaim struct {
	fn string
	of print
}

func NewTries() *Tries { return &Tries{used: map[ofClaim]bool{}, found: map[ofClaim][]byte{}} }

func (t *Tries) uses(at ofClaim) {
	if t != nil {
		t.lock.Lock()
		defer t.lock.Unlock()
		t.used[at] = true
	}
}

func (t *Tries) keep(at ofClaim, proof []byte) {
	t.lock.Lock()
	defer t.lock.Unlock()
	t.found[at] = bytes.Clone(proof)
}

// find gives what a try found, or says whether what is kept for all may be asked.
func (t *Tries) find(at ofClaim) (proof []byte, ask bool) {
	t.lock.Lock()
	defer t.lock.Unlock()
	return t.found[at], t.used[at]
}
