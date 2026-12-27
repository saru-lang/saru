// Package versions compares the speed of the same program made by two versions of Saru.
// Each version is a checkout of this repository, and makes the program from its own
// sources, so that the comparison goes on when the language or a name of the library
// changes. The commands bench and bench/library use it.
package versions

import (
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
)

// A Version is a checkout with its compiler.
type Version struct {
	Dir  string // the root of the checkout
	saru string
	made string // where its programs are
}

// Open makes the compiler of a checkout. The programs that it builds are put into made.
func Open(checkout, made string) (*Version, error) {
	dir, err := filepath.Abs(checkout)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(made, 0o755); err != nil {
		return nil, err
	}
	v := &Version{Dir: dir, saru: filepath.Join(made, "saru"), made: made}
	return v, v.do("go", "build", "-o", v.saru, "./cmd/saru")
}

func (v *Version) do(command string, args ...string) error {
	c := exec.Command(command, args...)
	c.Dir = v.Dir
	if out, err := c.CombinedOutput(); err != nil {
		return fmt.Errorf("in %s: %s %s: %w\n%s", v.Dir, command, strings.Join(args, " "), err, out)
	}
	return nil
}

// Build makes a program of a function in the first of some directories that has Saru, as a
// program may have stood in another place in an older version. It gives "" if none has.
func (v *Version) Build(name, fn string, dirs ...string) (string, error) {
	for _, dir := range dirs {
		if files, err := filepath.Glob(filepath.Join(v.Dir, dir, "*.sa")); err != nil {
			return "", err
		} else if len(files) == 0 {
			continue
		}
		if _, err := os.Stat(filepath.Join(v.Dir, dir, "main.sa")); err == nil {
			// The command makes a program of a function only where there is no main.
			without := filepath.Join(v.made, "without", name)
			if err := os.CopyFS(without, os.DirFS(filepath.Join(v.Dir, dir))); err != nil {
				return "", err
			}
			if err := os.Remove(filepath.Join(without, "main.sa")); err != nil {
				return "", err
			}
			dir = without
		}
		exe := filepath.Join(v.made, name)
		return exe, v.do(v.saru, "build", "-o", exe, dir, fn)
	}
	return "", nil
}

// ErrOther says that the two programs do not give the same, so that their times say nothing.
var ErrOther = errors.New("gives another result")

// A Change is how the time of one program differs between the versions.
type Change struct {
	Old, New float64 // the medians, in the unit of the times
	// Ratio is that of the new time to the old one, in the middle of all pairs of runs,
	// and Low and High are what it lies between with a certainty of 98%.
	Ratio, Low, High float64
}

// Compare runs the old and the new program by turns, so that what slows the machine down
// for a while meets both. Each number is the time of a run. The first pair is left out,
// because it loads the programs.
func Compare(pairs int, old, new func() (float64, error)) (Change, error) {
	var olds, news, ratios []float64
	for i := range pairs + 1 {
		var a, b float64
		var err, err2 error
		if i%2 == 0 {
			a, err = old()
			b, err2 = new()
		} else {
			b, err2 = new()
			a, err = old()
		}
		if err := errors.Join(err, err2); err != nil {
			return Change{}, err
		}
		if a <= 0 || b <= 0 {
			return Change{}, errors.New("a run took no time")
		}
		if i > 0 {
			olds, news, ratios = append(olds, a), append(news, b), append(ratios, b/a)
		}
	}
	slices.Sort(ratios)
	k := outside(pairs)
	return Change{Old: median(olds), New: median(news), Ratio: median(ratios), Low: ratios[k], High: ratios[pairs-1-k]}, nil
}

// outside says how many of n sorted values can be left out at each end so that the median
// of all there could be still lies between the others, but for two times in a hundred. How
// the values are spread does not matter.
func outside(n int) int {
	k, few := 0, 0.0 // few is how likely it is that at most k values are below the median
	for term := math.Pow(0.5, float64(n)); k < n/2; k++ {
		if few += term; 2*few > 0.02 {
			break
		}
		term *= float64(n-k) / float64(k+1)
	}
	return max(0, k-1)
}

func median(xs []float64) float64 {
	xs = slices.Sorted(slices.Values(xs))
	return (xs[(len(xs)-1)/2] + xs[len(xs)/2]) / 2
}

// Limit is how much slower a program has to be to count as slower, and Sure is what the
// lower end of its ratio has to be above. On the machines of GitHub, 568 comparisons of a
// version with itself gave one ratio above Limit, and no lower end above 1.02. A program
// of the same instructions at other places can still be slower on one kind of processor.
const (
	Limit = 1.05
	Sure  = 1.03
)

func (c Change) Slower() bool { return c.Ratio > Limit && c.Low > Sure }

// A Report is a table in Markdown, with what has become slower.
type Report struct {
	W      io.Writer
	Slower []string
	ratios []float64
}

func (r *Report) Head(what string) {
	fmt.Fprintf(r.W, "| %s | Old | New | New to old | Between |\n| --- | --- | --- | --- | --- |\n", what)
}

// Row measures one program, and once more if it seems slower. It counts as slower only if
// both say so. show writes a time.
func (r *Report) Row(name string, pairs int, show func(float64) string, old, new func() (float64, error)) error {
	c, err := Compare(pairs, old, new)
	if err == nil && c.Slower() {
		var again Change
		if again, err = Compare(pairs, old, new); err == nil && again.Ratio < c.Ratio {
			c = again
		}
	}
	if errors.Is(err, ErrOther) {
		r.Skip(name, "the versions give different results")
		return nil
	}
	if err != nil {
		return fmt.Errorf("%s: %w", name, err)
	}
	note := ""
	if c.Slower() {
		note = ", **slower**"
		r.Slower = append(r.Slower, fmt.Sprintf("%s takes %.2f times as long: %s before, %s now", name, c.Ratio, show(c.Old), show(c.New)))
	}
	r.ratios = append(r.ratios, c.Ratio)
	fmt.Fprintf(r.W, "| %s | %s | %s | %.2f%s | %.2f to %.2f |\n", name, show(c.Old), show(c.New), c.Ratio, note, c.Low, c.High)
	return nil
}

// Skip says why a program is not compared.
func (r *Report) Skip(name, why string) { fmt.Fprintf(r.W, "| %s | | | %s | |\n", name, why) }

// End writes the mean, and adds what is slower to a file, if one is given.
func (r *Report) End(file string) error {
	if len(r.ratios) > 0 {
		sum := 0.0
		for _, x := range r.ratios {
			sum += math.Log(x)
		}
		fmt.Fprintf(r.W, "\nOn the whole %.3f, the geometric mean of %d.\n\n", math.Exp(sum/float64(len(r.ratios))), len(r.ratios))
	}
	if file == "" || len(r.Slower) == 0 {
		return nil
	}
	f, err := os.OpenFile(file, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	for _, s := range r.Slower {
		fmt.Fprintln(f, "- "+s)
	}
	return f.Close()
}
