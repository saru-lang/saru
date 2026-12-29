package toolchain

import (
	"bytes"
	"cmp"
	"encoding/binary"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"sort"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/pkg/packages"
	"github.com/saru-lang/saru/std"
)

// Profile says how fast a program is and where its time goes.
type Profile struct {
	Runs      int           `json:"runs"`
	Fastest   time.Duration `json:"fastest_ns"`
	Median    time.Duration `json:"median_ns"`
	Processor time.Duration `json:"processor_ns"` // of the run that took the least
	Memory    int64         `json:"memory_bytes"` // the most that a run needed
	Samples   int           `json:"samples"`
	Lines     []Hot         `json:"lines"`
	Functions []Hot         `json:"functions"`
	Copies    []Copied      `json:"copies"`
}

// Copied is a place that changed what a Shared has while others owned it too, so that it made a
// copy first. Times and Bytes are those of one run.
type Copied struct {
	Times    int64    `json:"times"`
	Bytes    int64    `json:"bytes"`
	Function string   `json:"function"`
	Pos      core.Pos `json:"position"`
	Text     string   `json:"text"`
}

// Hot is a place that takes time. Share is its part of all samples.
type Hot struct {
	Share    float64  `json:"share"`
	Function string   `json:"function"`
	Pos      core.Pos `json:"position,omitzero"`
	Text     string   `json:"text,omitempty"`
	// Within is the part of the runtime that takes most of the time that the
	// line spends there, and WithinShare how much of all samples that is.
	Within      string  `json:"within,omitempty"`
	WithinShare float64 `json:"within_share,omitempty"`
}

// Perf measures fn on the arguments given, which it runs again and again. An
// argument "-" is input, which is read once.
func Perf(dir, fn string, args []string, input io.Reader) (*Result, *Profile, error) {
	r, f, err := proved(dir, fn)
	if f == nil {
		return r, nil, err
	}
	tmp, err := os.MkdirTemp("", "saru-perf")
	if err != nil {
		return nil, nil, err
	}
	defer os.RemoveAll(tmp)
	var in []byte
	if slices.Contains(args, "-") {
		if in, err = io.ReadAll(input); err != nil {
			return nil, nil, err
		}
	}
	plain, watched := filepath.Join(tmp, "plain"), filepath.Join(tmp, "watched")
	code, _, err := image(r.program, f, native.Options{Target: Host()})
	if err != nil {
		return nil, nil, err
	}
	if err := install(plain, code); err != nil {
		return nil, nil, err
	}
	code, made, err := image(r.program, f, native.Options{Target: Host(), Profile: true})
	if err != nil {
		return nil, nil, err
	}
	if err := install(watched, code); err != nil {
		return nil, nil, err
	}

	p := &Profile{}
	var took []time.Duration
	if _, _, err := measure(plain, args, in, nil, false); err != nil { // the system looks a new program over
		return nil, nil, err
	}
	for start := time.Now(); len(took) < 5 || len(took) < 200 && time.Since(start) < 2*time.Second; {
		t, use, err := measure(plain, args, in, nil, false)
		if err != nil {
			return nil, nil, err
		}
		took = append(took, t)
		cpu := time.Duration(use.Utime.Nano() + use.Stime.Nano())
		if len(took) == 1 || cpu < p.Processor {
			p.Processor = cpu
		}
		memory := use.Maxrss
		if runtime.GOOS == "linux" {
			memory *= 1024
		}
		p.Memory = max(p.Memory, memory)
	}
	slices.Sort(took)
	p.Runs, p.Fastest, p.Median = len(took), took[0], took[len(took)/2]

	file, err := os.Create(filepath.Join(tmp, "samples"))
	if err != nil {
		return nil, nil, err
	}
	defer file.Close()
	if err := file.Truncate(native.SampleBytes); err != nil {
		return nil, nil, err
	}
	root, err := packages.Load(dir)
	if err != nil {
		return nil, nil, err
	}
	c := &counter{marks: made.Marks, size: uint64(len(code)), root: root, sources: maps.Clone(root.Files), lines: map[native.Mark]map[string]int{}}
	for start := time.Now(); c.all < 2000 && time.Since(start) < 3*time.Second; {
		if _, err := file.WriteAt(make([]byte, 8*native.SampleHead), 0); err != nil {
			return nil, nil, err
		}
		if _, _, err := measure(watched, args, in, file, true); err != nil {
			return nil, nil, err
		}
		b := make([]byte, native.SampleBytes)
		if _, err := file.ReadAt(b, 0); err != nil {
			return nil, nil, err
		}
		c.count(b)
	}
	p.Samples = c.all
	p.Lines, p.Functions = c.hot()
	if len(made.Copies) > 0 {
		if p.Copies, err = copies(r.program, f, tmp, args, in); err != nil {
			return nil, nil, err
		}
		for i, x := range p.Copies {
			p.Copies[i].Text = c.text(x.Pos)
		}
	}
	return r, p, nil
}

// copies runs a program that counts the copies of what a Shared has. That one is made only for
// this, so the times are those of a program that counts nothing.
func copies(prog *core.Program, f *core.Fn, tmp string, args []string, in []byte) ([]Copied, error) {
	return copiesWith(prog, f, tmp, args, in, ir.Trial{})
}

func copiesWith(prog *core.Program, f *core.Fn, tmp string, args []string, in []byte, trial ir.Trial) ([]Copied, error) {
	code, made, err := image(prog, f, native.Options{Target: Host(), Copies: true, Trial: trial})
	if err != nil {
		return nil, err
	}
	exe := filepath.Join(tmp, "counted")
	if err := install(exe, code); err != nil {
		return nil, err
	}
	file, err := os.Create(filepath.Join(tmp, "copies"))
	if err != nil {
		return nil, err
	}
	defer file.Close()
	if err := file.Truncate(native.CopyBytes); err != nil {
		return nil, err
	}
	if _, _, err := measure(exe, args, in, file, false); err != nil {
		return nil, err
	}
	b := make([]byte, native.CopyBytes)
	if _, err := file.ReadAt(b, 0); err != nil {
		return nil, err
	}
	var out []Copied
	for i, at := range made.Copies[:min(len(made.Copies), ir.MostCopies)] {
		word := func(k int) int64 { return int64(binary.LittleEndian.Uint64(b[16*i+8*k:])) }
		if word(0) > 0 {
			out = append(out, Copied{Times: word(0), Bytes: word(1), Function: at.Fn, Pos: at.Pos})
		}
	}
	slices.SortStableFunc(out, func(a, b Copied) int { return cmp.Compare(b.Bytes, a.Bytes) })
	return out, nil
}

func measure(exe string, args []string, in []byte, samples *os.File, send bool) (time.Duration, *syscall.Rusage, error) {
	c := exec.Command(exe, args...)
	c.Stderr = os.Stderr
	if in != nil {
		c.Stdin = bytes.NewReader(in)
	}
	if samples != nil {
		c.ExtraFiles = []*os.File{samples} // which is file 3
	}
	start := time.Now()
	err := c.Start()
	if err == nil {
		over := make(chan bool)
		var sent sync.WaitGroup
		if send {
			sent.Go(func() { sendSamples(c.Process, samples, over) })
		}
		err = c.Wait()
		close(over)
		sent.Wait()
	}
	if err != nil {
		return 0, nil, fmt.Errorf("the program does not finish: %w", err)
	}
	return time.Since(start), c.ProcessState.SysUsage().(*syscall.Rusage), nil
}

// counter adds up samples by the statement they fall on, and among those by
// the part of the runtime that the statement was using, or "".
type counter struct {
	marks   []native.Mark
	size    uint64 // the bytes of the program, of which the code is a part
	root    *frontend.Package
	sources map[string]string
	lines   map[native.Mark]map[string]int
	all     int
}

func (c *counter) count(b []byte) {
	word := func(i int) uint64 { return binary.LittleEndian.Uint64(b[8*i:]) }
	base := word(1)
	at := func(address uint64) *native.Mark {
		if address < base || address >= base+c.size {
			return nil
		}
		i := max(sort.Search(len(c.marks), func(i int) bool { return uint64(c.marks[i].At) > address-base })-1, 0)
		if i > 0 && uint64(c.marks[i].At) == address-base && c.marks[i-1].Fn == native.TheSystem {
			i--
		}
		return &c.marks[i]
	}
	n := min(int(word(0)), native.Samples)
	for i := range n {
		m, within := at(word(native.SampleHead+2*i)), ""
		if m == nil {
			m = &native.Mark{}
			m.Fn = native.TheSystem
		}
		if m.Pos.Line == 0 {
			// The runtime works for the statement that it returns to.
			if from := at(word(native.SampleHead+1+2*i) - 4); from != nil && from.Pos.Line > 0 {
				m, within = from, m.Fn
			}
		}
		if m.Fn == native.Waiting && runtime.GOOS == "darwin" {
			continue // each thread is asked, whether it computes or not
		}
		key := native.Mark{Place: m.Place}
		key.Pos.Col = 0
		if c.lines[key] == nil {
			c.lines[key] = map[string]int{}
		}
		c.lines[key][within]++
		c.all++
	}
}

func (c *counter) hot() (lines, functions []Hot) {
	share := func(n int) float64 { return float64(n) / float64(c.all) }
	whole := map[string]int{}
	for m, parts := range c.lines {
		h := Hot{Function: m.Fn, Pos: m.Pos}
		n, most := 0, 0
		for _, part := range slices.Sorted(maps.Keys(parts)) {
			n += parts[part]
			if part != "" && parts[part] > most {
				most = parts[part]
				h.Within, h.WithinShare = part, share(most)
			}
		}
		h.Share = share(n)
		if m.Pos.Line > 0 {
			h.Text = c.text(m.Pos)
		}
		lines = append(lines, h)
		whole[m.Fn] += n
	}
	for name, n := range whole {
		functions = append(functions, Hot{Function: name, Share: share(n)})
	}
	for _, hs := range [][]Hot{lines, functions} {
		slices.SortFunc(hs, func(a, b Hot) int {
			if a.Share != b.Share {
				if a.Share > b.Share {
					return -1
				}
				return 1
			}
			return strings.Compare(a.Function+a.Pos.String(), b.Function+b.Pos.String())
		})
	}
	return lines, functions
}

// text gives a line of the program.
func (c *counter) text(p core.Pos) string {
	src, ok := c.sources[p.File]
	if !ok {
		dir := path.Dir(p.File)
		maps.Copy(c.sources, std.Module(dir))
		maps.Copy(c.sources, moduleOf(c.root, dir))
		src = c.sources[p.File]
	}
	if all := strings.Split(src, "\n"); p.Line <= len(all) {
		return strings.TrimSpace(all[p.Line-1])
	}
	return ""
}
