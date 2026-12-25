package verify

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/saru-lang/saru/pkg/cache"
	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/kernel"
)

func put(t *testing.T, l *library, p print) {
	t.Helper()
	if err := l.store(claim, p, &kernel.Step{}); err != nil {
		t.Error(err)
	}
	if err := l.save(); err != nil {
		t.Error(err)
	}
}

var claim = &Obligation{Fn: "f"}

// Checks in several worktrees write the same file at once.
func TestNoCheckLosesTheProofsOfAnother(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	const checks = 32
	var wg sync.WaitGroup
	for i := range checks {
		wg.Go(func() {
			l := openLibrary(dir, false, now)
			l.load(claim, print{})
			put(t, l, print{byte(i)})
		})
	}
	wg.Wait()
	l := openLibrary(dir, false, now)
	for i := range checks {
		if l.load(claim, print{byte(i)}) == nil {
			t.Errorf("proof %d is lost", i)
		}
	}
}

func TestUnusedProofsAreForgotten(t *testing.T) {
	dir, start := t.TempDir(), time.Now()
	used, unused, late := print{1}, print{2}, print{3}
	l := openLibrary(dir, false, start)
	put(t, l, used)
	put(t, l, unused)
	l = openLibrary(dir, false, start.Add(cache.Unused/2))
	if l.load(claim, used) == nil {
		t.Fatal("a proof is lost")
	}
	if err := l.save(); err != nil {
		t.Fatal(err)
	}
	after := start.Add(cache.Unused + 48*time.Hour)
	put(t, openLibrary(dir, false, after), late)
	l = openLibrary(dir, false, after)
	for p, want := range map[print]bool{used: true, unused: false, late: true} {
		if got := l.load(claim, p) != nil; got != want {
			t.Errorf("proof %d is there: %v, want %v", p[0], got, want)
		}
	}
}

func TestDamagedFileCostsOnlyProofs(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	l := openLibrary(dir, false, now)
	for i := range 50 {
		if err := l.store(claim, print{byte(i)}, &kernel.Step{}); err != nil {
			t.Fatal(err)
		}
	}
	if err := l.save(); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(dir, l.shelfOf(claim))
	whole, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range []int{0, 1, len(whole) / 2, len(whole) - 1} {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			if err := os.WriteFile(file, whole[:n], 0o644); err != nil {
				t.Fatal(err)
			}
			put(t, openLibrary(dir, false, now), print{99})
			if openLibrary(dir, false, now).load(claim, print{99}) == nil {
				t.Error("the file stays damaged")
			}
		})
	}
}

func TestStdStandsApart(t *testing.T) {
	std, own := &Obligation{Fn: "f", Pos: core.Pos{File: "std/time/time.sa"}}, &Obligation{Fn: "f", Pos: core.Pos{File: "time.sa"}}
	for _, c := range []struct {
		std  bool
		of   *Obligation
		part string
	}{{false, std, "std"}, {false, own, "own"}, {true, own, "std"}} {
		file := openLibrary("", c.std, time.Now()).shelfOf(c.of)
		if part, _, _ := strings.Cut(file, string(filepath.Separator)); part != c.part {
			t.Errorf("%s with std %v is in %s, want %s", c.of.Pos.File, c.std, part, c.part)
		}
	}
}

// A file may have far more proofs than a check asks for. The others stay in it.
func TestOnlyWhatIsWantedIsRead(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	wanted, other, late := print{1}, print{2}, print{3}
	l := openLibrary(dir, false, now)
	put(t, l, wanted)
	put(t, l, other)
	l = openLibrary(dir, false, now)
	l.want([]*Obligation{claim, claim}, []print{wanted, late})
	if l.load(claim, wanted) == nil || l.load(claim, other) != nil {
		t.Fatal("the library has another proof than the wanted one")
	}
	if err := l.store(claim, late, &kernel.Step{}); err != nil {
		t.Fatal(err)
	}
	if err := l.close(claim); err != nil {
		t.Fatal(err)
	}
	if s := l.shelf(claim); s.proofs != nil {
		t.Errorf("a closed shelf holds %d proofs", len(s.proofs))
	}
	if l.load(claim, late) == nil {
		t.Error("a closed shelf is not read again")
	}
	l = openLibrary(dir, false, now)
	for _, p := range []print{wanted, other, late} {
		if l.load(claim, p) == nil {
			t.Errorf("proof %d is lost", p[0])
		}
	}
}
