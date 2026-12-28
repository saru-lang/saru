package verify

import (
	"bytes"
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
	if err := l.store(some, p, &kernel.Step{}, 7); err != nil {
		t.Error(err)
	}
	if err := l.save(); err != nil {
		t.Error(err)
	}
}

var some = &Obligation{Fn: "f"}

func lost(l *library, p print) bool {
	proof, spent := l.load(some, p)
	return proof == nil || spent != 7
}

// Checks in several worktrees write the same file at once.
func TestNoCheckLosesTheProofsOfAnother(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	const checks = 32
	var wg sync.WaitGroup
	for i := range checks {
		wg.Go(func() {
			l := openLibrary(Options{Proofs: dir}, now)
			l.load(some, print{})
			put(t, l, print{byte(i)})
		})
	}
	wg.Wait()
	l := openLibrary(Options{Proofs: dir}, now)
	for i := range checks {
		if lost(l, print{byte(i)}) {
			t.Errorf("proof %d is lost", i)
		}
	}
}

func TestUnusedProofsAreForgotten(t *testing.T) {
	dir, start := t.TempDir(), time.Now()
	used, unused, late := print{1}, print{2}, print{3}
	l := openLibrary(Options{Proofs: dir}, start)
	put(t, l, used)
	put(t, l, unused)
	l = openLibrary(Options{Proofs: dir}, start.Add(cache.Unused/2))
	if lost(l, used) {
		t.Fatal("a proof is lost")
	}
	if err := l.save(); err != nil {
		t.Fatal(err)
	}
	after := start.Add(cache.Unused + 48*time.Hour)
	put(t, openLibrary(Options{Proofs: dir}, after), late)
	l = openLibrary(Options{Proofs: dir}, after)
	for p, want := range map[print]bool{used: true, unused: false, late: true} {
		if got := !lost(l, p); got != want {
			t.Errorf("proof %d is there: %v, want %v", p[0], got, want)
		}
	}
}

func TestDamagedFileCostsOnlyProofs(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	l := openLibrary(Options{Proofs: dir}, now)
	for i := range 50 {
		if err := l.store(some, print{byte(i)}, &kernel.Step{}, 7); err != nil {
			t.Fatal(err)
		}
	}
	if err := l.save(); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(dir, l.shelfOf(some))
	whole, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	for _, n := range []int{0, 1, 4, 5, 4 + 50*headSize, len(whole) / 2, len(whole) - 1} {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			if err := os.WriteFile(file, whole[:n], 0o644); err != nil {
				t.Fatal(err)
			}
			put(t, openLibrary(Options{Proofs: dir}, now), print{99})
			if lost(openLibrary(Options{Proofs: dir}, now), print{99}) {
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
		file := openLibrary(Options{Std: c.std}, time.Now()).shelfOf(c.of)
		if part, _, _ := strings.Cut(file, string(filepath.Separator)); part != c.part {
			t.Errorf("%s with std %v is in %s, want %s", c.of.Pos.File, c.std, part, c.part)
		}
	}
}

// A file may have far more proofs than a check asks for. The others stay in it.
func TestOnlyWhatIsWantedIsRead(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	wanted, other, late := print{1}, print{2}, print{3}
	l := openLibrary(Options{Proofs: dir}, now)
	put(t, l, wanted)
	put(t, l, other)
	l = openLibrary(Options{Proofs: dir}, now)
	l.want([]*claim{{Obligation: some, name: wanted}, {Obligation: some, name: late}})
	if lost(l, wanted) || !lost(l, other) {
		t.Fatal("the library has another proof than the wanted one")
	}
	if err := l.store(some, late, &kernel.Step{}, 7); err != nil {
		t.Fatal(err)
	}
	if err := l.close(some); err != nil {
		t.Fatal(err)
	}
	if s := l.shelf(some); s.proofs != nil {
		t.Errorf("a closed shelf holds %d proofs", len(s.proofs))
	}
	if lost(l, late) {
		t.Error("a closed shelf is not read again")
	}
	l = openLibrary(Options{Proofs: dir}, now)
	for _, p := range []print{wanted, other, late} {
		if lost(l, p) {
			t.Errorf("proof %d is lost", p[0])
		}
	}
}

// A name that many functions have has a long file. What is not in it is seen by the heads, and
// the proofs behind them need not even be whole for that.
func TestHeadsTellWhatIsThere(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	l := openLibrary(Options{Proofs: dir}, now)
	for i := range 100 {
		if err := l.store(some, print{byte(i)}, &kernel.Step{Rule: kernel.Rule(i)}, 7); err != nil {
			t.Fatal(err)
		}
	}
	if err := l.save(); err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(dir, l.shelfOf(some))
	all := readShelf(file, nil)
	if len(all) != 100 {
		t.Fatalf("there are %d proofs", len(all))
	}
	for i := range 100 {
		p := print{byte(i)}
		one := readShelf(file, map[print]bool{p: true, {200}: true})
		if len(one) != 1 || one[p] == nil || !bytes.Equal(one[p].proof, all[p].proof) || one[p].used != all[p].used {
			t.Errorf("proof %d is another one by itself: %v", i, one)
		}
	}
	if got := readShelf(file, map[print]bool{{200}: true}); len(got) != 0 {
		t.Errorf("nobody has kept %v", got)
	}
}

// The steps that are kept with a proof are those of the search that found it, so another
// one does not count them.
func TestAnotherSearchFindsNoKeptProofs(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	o := &Obligation{Fn: "f", Env: &kernel.Env{}, Sequent: kernel.Sequent{Goal: kernel.Num(0)}}
	of := func(search string) print { return (&printer{search: search}).of(o, o.Sequent) }
	put(t, openLibrary(Options{Proofs: dir}, now), of("this"))
	l := openLibrary(Options{Proofs: dir}, now)
	if lost(l, of("this")) {
		t.Error("the search does not find its own proof")
	}
	if !lost(l, of("another")) {
		t.Error("another search counts steps that are not its own")
	}
}
