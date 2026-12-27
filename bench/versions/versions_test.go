package versions

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func times(xs ...float64) func() (float64, error) {
	i := -1
	return func() (float64, error) { i++; return xs[i%len(xs)], nil }
}

func TestOutside(t *testing.T) {
	// Of 11 values, 9 in a row have the median between their ends more than 98% of the time.
	for n, want := range map[int]int{1: 0, 5: 0, 8: 0, 11: 1, 21: 4} {
		if got := outside(n); got != want {
			t.Errorf("of %d values %d are left out, not %d", n, got, want)
		}
	}
}

func TestSlower(t *testing.T) {
	for _, c := range []struct {
		name string
		old  []float64
		new  []float64
		want bool
	}{
		{"the same", []float64{100}, []float64{100}, false},
		{"a little slower", []float64{100}, []float64{104}, false},
		{"slower", []float64{100}, []float64{120}, true},
		{"faster", []float64{120}, []float64{100}, false},
		{"slower, but not each time", []float64{100}, []float64{120, 100, 130}, false},
		{"one run that was disturbed", []float64{100}, []float64{100, 100, 100, 100, 100, 900, 100, 100, 100, 100, 100, 100}, false},
	} {
		var out strings.Builder
		r := &Report{W: &out}
		if err := r.Row(c.name, 11, func(float64) string { return "" }, times(c.old...), times(c.new...)); err != nil {
			t.Fatal(err)
		}
		if got := len(r.Slower) > 0; got != c.want {
			t.Errorf("%s: %v\n%s", c.name, got, &out)
		}
	}
}

// What was slow only while something else ran is measured again.
func TestSlowerOnlyOnce(t *testing.T) {
	n := 0
	r := &Report{W: &strings.Builder{}}
	new := func() (float64, error) {
		if n++; n <= 12 {
			return 150, nil
		}
		return 100, nil
	}
	if err := r.Row("p", 11, func(float64) string { return "" }, times(100), new); err != nil || len(r.Slower) > 0 {
		t.Error(r.Slower, err)
	}
}

func TestOtherResults(t *testing.T) {
	var out strings.Builder
	r := &Report{W: &out}
	other := func() (float64, error) { return 0, ErrOther }
	if err := r.Row("p", 3, nil, times(1), other); err != nil || !strings.Contains(out.String(), "different results") {
		t.Error(&out, err)
	}
}

func TestFileOfWhatIsSlower(t *testing.T) {
	file := filepath.Join(t.TempDir(), "slower")
	for range 2 {
		r := &Report{W: &strings.Builder{}, Slower: []string{"p takes long"}}
		if err := r.End(file); err != nil {
			t.Fatal(err)
		}
	}
	if b, err := os.ReadFile(file); err != nil || string(b) != "- p takes long\n- p takes long\n" {
		t.Errorf("%q %v", b, err)
	}
}
