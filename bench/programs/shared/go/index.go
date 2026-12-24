package shared

// Index leads from numbers to places in a list. It does for this one use what a
// map does, in less time. Linear probing, half full at most.
type Index struct {
	slots []slot
	used  int
	shift int // leaves as many bits of a hash as slots need
}

type slot struct {
	key  int64
	next uint32 // the place and 1, or 0 in a free slot
}

func NewIndex() Index { return Index{make([]slot, 1024), 0, 54} }

func (x *Index) slot(key int64) *slot {
	slots := x.slots
	for at := uint64(key) * 0x9E3779B97F4A7C15 >> (x.shift & 63); ; at++ {
		if s := &slots[at&uint64(len(slots)-1)]; s.next == 0 || s.key == key {
			return s
		}
	}
}

func (x *Index) Find(key int64) (place uint32, ok bool) {
	next := x.slot(key).next
	return next - 1, next != 0
}

// Add tells whether the key is new. If not, it keeps its place.
func (x *Index) Add(key int64, place uint32) bool {
	s := x.slot(key)
	if s.next != 0 {
		return false
	}
	if x.used++; x.used*2 > len(x.slots) {
		old := x.slots
		x.slots = make([]slot, 2*len(old))
		x.shift--
		for _, s := range old {
			if s.next != 0 {
				*x.slot(s.key) = s
			}
		}
		s = x.slot(key)
	}
	*s = slot{key, place + 1}
	return true
}
