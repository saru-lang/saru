package measure

import (
	"testing"
	"time"
)

func TestSumUp(t *testing.T) {
	var runs []Run
	for _, ms := range []int{50, 10, 20, 40, 30} {
		runs = append(runs, Run{Took: time.Duration(ms) * time.Millisecond, Memory: int64(ms) << 20})
	}
	if f := SumUp(runs); f.Ms != 30 || f.MB != 30 || f.Spread != 20.0/30 {
		t.Error(f)
	}
}
