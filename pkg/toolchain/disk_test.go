package toolchain

import (
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/interp"
	"github.com/saru-lang/saru/std"
)

// TestDiskIsThatOfTheSystem does the same random steps with files of the system
// and in the model of std::fs::disk. What is read on the way and what the
// files have at the end is what the model says. Nothing here compares what is
// left after a loss of power, which the model takes for granted.
func TestDiskIsThatOfTheSystem(t *testing.T) {
	t.Parallel()
	const runs, steps = 300, 16
	spec, code, told := "use std::errors\nuse std::fs::disk\n", "", []string{}
	claim := func(format string, args ...any) {
		claimed := fmt.Sprintf(format, args...)
		spec += fmt.Sprintf("\nlaw claim%d(n: int):\n    require %s\n    ensure n == n\n", len(told), claimed)
		code += fmt.Sprintf("proof claim%d(n: int):\n    pass\n\n", len(told))
		told = append(told, claimed)
	}
	const empty = "disk.Disk([], [], [], [], false)"
	for seed := range runs {
		w := &world{t: t, dir: t.TempDir(), r: rand.New(rand.NewPCG(uint64(seed), 7)), open: map[int]*os.File{}, how: map[int]string{}}
		for range steps {
			w.step()
		}
		did := strings.Join(w.steps, ", ")
		claim("disk.canExplain(%s, [%s]) and not disk.after(%s, [%s]).isLost", empty, did, empty, did)
		for _, name := range paths {
			holds := "None"
			if b, err := os.ReadFile(filepath.Join(w.dir, name)); err == nil {
				holds = fmt.Sprintf("Some(%s)", quoted(string(b)))
			}
			claim("disk.holds(disk.after(%s, [%s]), %q) == %s", empty, did, name, holds)
			// A disk may have all of it already.
			claim("disk.canLeave(disk.after(%s, [%s]), %q, %s)", empty, did, name, holds)
		}
		for _, f := range w.open {
			f.Close()
		}
	}
	prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": spec, "a.sa": code}, Shown: true}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	for i, claimed := range told {
		s := prog.Spec(fmt.Sprintf("claim%d", i))
		if ok, err := interp.Admits(prog, s, []*interp.Value{interp.IntValue(0)}); !ok || err != nil {
			t.Fatalf("%v, but the system did not do %s", err, claimed)
		}
	}
}

// TestDiskMayLoseWhatWasNotSynced says after which steps the model lets a file with
// "x" go. The model is not to expect more of a disk than this.
func TestDiskMayLoseWhatWasNotSynced(t *testing.T) {
	t.Parallel()
	const write, dir, sync = `disk.Opened(%q, disk.CreateOrTruncate(0o666), 3), disk.Written(3, "x")`, `disk.Opened(%q, disk.ReadOnly, 4)`, `disk.Synced(%d)`
	file := func(name string) string { return fmt.Sprintf(write, name) + ", " + fmt.Sprintf(sync, 3) }
	synced := func(name string) string { return fmt.Sprintf(dir, name) + ", " + fmt.Sprintf(sync, 4) }
	made := `disk.DirectoryCreated("d", 0o777), `
	for _, c := range []struct {
		name, path, steps string
		kept              bool
	}{
		{"all is synced", "a", file("a") + ", " + synced("."), true},
		{"the file is not", "a", fmt.Sprintf(write, "a") + ", " + synced("."), false},
		{"its name is not", "a", file("a"), false},
		{"another directory is", "a", file("a") + ", " + synced("d"), false},
		{"all is synced below a new directory", "d/a", made + file("d/a") + ", " + synced("d") + ", " + synced("."), true},
		{"the new directory has no name yet", "d/a", made + file("d/a") + ", " + synced("d"), false},
		{"the one above the new directory has none", "d/e/a", made + `disk.DirectoryCreated("d/e", 0o777), ` + file("d/e/a") + ", " + synced("d/e") + ", " + synced("d"), false},
		{"a new directory elsewhere", "a", file("a") + ", " + synced(".") + ", " + strings.TrimSuffix(made, ", "), true},
		{"the sync of the directory failed", "a", file("a") + ", " + fmt.Sprintf(dir, ".") + ", disk.SyncFailed(4), disk.Synced(4)", false},
		{"the sync of the file failed", "a", fmt.Sprintf(write, "a") + ", disk.SyncFailed(3), disk.Synced(3), " + synced("."), false},
		{"it was removed", "a", file("a") + ", " + synced(".") + `, disk.Removed("a")`, false},
	} {
		after := fmt.Sprintf("disk.after(disk.Disk([], [], [], [], false), [%s])", c.steps)
		spec := fmt.Sprintf(`use std::fs::disk

law kept(n: int):
    require disk.isKept(%[1]s, %[2]q)
    ensure n == n

law gone(n: int):
    require disk.canLeave(%[1]s, %[2]q, None) or disk.canLeave(%[1]s, %[2]q, Some("y"))
    ensure n == n
`, after, c.path)
		prog, d := frontend.Load(&frontend.Package{Files: map[string]string{"spec.sa": spec, "a.sa": "proof kept(n: int):\n    pass\n\nproof gone(n: int):\n    pass\n"}, Shown: true}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		for law, want := range map[string]bool{"kept": c.kept, "gone": !c.kept} {
			if got, err := interp.Admits(prog, prog.Spec(law), []*interp.Value{interp.IntValue(0)}); err != nil || got != want {
				t.Errorf("%s: %s is %v, %v", c.name, law, got, err)
			}
		}
	}
}

var paths = []string{"a", "b", "a.new", "d/c"}

// A world is a directory, and what a program did there.
type world struct {
	t     *testing.T
	dir   string
	r     *rand.Rand
	open  map[int]*os.File // by the numbers that the model has for them
	how   map[int]string
	steps []string
}

func (w *world) did(format string, args ...any) {
	w.steps = append(w.steps, "disk."+fmt.Sprintf(format, args...))
}

func (w *world) must(err error) {
	if err != nil {
		w.t.Helper()
		w.t.Fatal(err, w.steps)
	}
}

func (w *world) path() string { return paths[w.r.IntN(len(paths))] }

func (w *world) data() string {
	b := make([]byte, w.r.IntN(5))
	for i := range b {
		b[i] = byte('a' + w.r.IntN(26))
	}
	return string(b)
}

// opens opens a file, in place of one that has the number.
func (w *world) opens(number int) {
	flags := map[string]int{
		"ReadOnly":         os.O_RDONLY,
		"CreateOrTruncate": os.O_RDWR | os.O_CREATE | os.O_TRUNC,
		"Append":           os.O_RDWR | os.O_CREATE | os.O_APPEND,
		"CreateNew":        os.O_RDWR | os.O_CREATE | os.O_EXCL,
		"ReadWrite":        os.O_RDWR | os.O_CREATE,
	}
	how := []string{"ReadOnly", "CreateOrTruncate", "Append", "CreateNew", "ReadWrite"}[w.r.IntN(5)]
	name := w.path()
	f, err := os.OpenFile(filepath.Join(w.dir, name), flags[how], 0o600)
	switch {
	case os.IsNotExist(err):
		w.did("Failed(%q, errors.NotFound)", name)
	case os.IsExist(err):
		w.did("Failed(%q, errors.Exists)", name)
	default:
		w.must(err)
		if old := w.open[number]; old != nil {
			old.Close()
		}
		w.open[number], w.how[number] = f, how
		if how == "CreateNew" || how == "CreateOrTruncate" {
			how += "(0o600)"
		}
		w.did("Opened(%q, disk.%s, %d)", name, how, number)
	}
}

// quoted writes bytes as a text of Saru.
func quoted(s string) string {
	var b strings.Builder
	b.WriteByte('"')
	for _, c := range []byte(s) {
		if 'a' <= c && c <= 'z' {
			b.WriteByte(c)
		} else {
			fmt.Fprintf(&b, `\x%02x`, c)
		}
	}
	return b.String() + `"`
}

func (w *world) step() {
	number := 3 + w.r.IntN(3)
	f := w.open[number]
	if f == nil || w.r.IntN(6) == 0 {
		w.opens(number)
		return
	}
	how := w.how[number]
	switch w.r.IntN(10) {
	case 0, 1:
		if how == "ReadOnly" {
			return
		}
		data := w.data()
		_, err := f.WriteString(data)
		w.must(err)
		w.did("Written(%d, %s)", number, quoted(data))
	case 2:
		data, start := w.data(), w.r.IntN(9)
		if how == "ReadOnly" || how == "Append" {
			return // Linux and macOS differ in the second one.
		}
		_, err := f.WriteAt([]byte(data), int64(start))
		w.must(err)
		w.did("WrittenAt(%d, %d, %s)", number, start, quoted(data))
	case 3:
		b := make([]byte, 1+w.r.IntN(6))
		n, _ := f.Read(b)
		w.did("Read(%d, %s, %v)", number, quoted(string(b[:n])), n == 0)
	case 4:
		b, start := make([]byte, 1+w.r.IntN(6)), w.r.IntN(9)
		n, err := f.ReadAt(b, int64(start))
		w.did("ReadAt(%d, %d, %s, %v)", number, start, quoted(string(b[:n])), err != nil)
	case 5:
		place := w.r.IntN(9)
		_, err := f.Seek(int64(place), 0)
		w.must(err)
		w.did("OffsetSet(%d, %d)", number, place)
	case 6:
		if how == "ReadOnly" {
			return
		}
		length := w.r.IntN(9)
		w.must(f.Truncate(int64(length)))
		w.did("Resized(%d, %d)", number, length)
	case 7:
		w.must(f.Sync())
		w.did("%s(%d)", []string{"Synced", "WriteBarrierSet"}[w.r.IntN(2)], number)
	case 8:
		from, to := w.path(), w.path()
		switch _, err := os.Stat(filepath.Join(w.dir, from)); {
		case err != nil:
			w.did("Failed(%q, errors.NotFound)", from)
		case w.r.IntN(3) == 0:
			w.must(os.Remove(filepath.Join(w.dir, from)))
			w.did("Removed(%q)", from)
		case w.r.IntN(3) == 0 && os.Link(filepath.Join(w.dir, from), filepath.Join(w.dir, to)) == nil:
			w.did("HardLinkCreated(%q, %q)", from, to)
		default:
			// The directory of the second one may not exist yet.
			if err := os.Rename(filepath.Join(w.dir, from), filepath.Join(w.dir, to)); os.IsNotExist(err) {
				w.did(`Failed("", errors.NotFound)`)
			} else {
				w.must(err)
				w.did("Renamed(%q, %q)", from, to)
			}
		}
	case 9:
		if os.Mkdir(filepath.Join(w.dir, "d"), 0o700) == nil {
			w.did(`DirectoryCreated("d", 0o700)`)
		}
	}
}

// TestLogKeepsWhatItAccepted refuses logs that would lose a record with the power.
func TestLogKeepsWhatItAccepted(t *testing.T) {
	t.Parallel()
	good := load(t, "../../examples/log")
	for _, c := range []struct{ name, old, new string }{
		{"it is as it stands", "", ""},
		{"it does not sync", "    synced = log.file.sync()\n", "    synced = written\n"},
		{"it syncs ahead of the write", "    written = log.file.write(line)\n", "    _ = log.file.sync()\n    written = log.file.write(line)\n"},
		{"it accepts what could not be synced", "        return synced\n", "        return Ok\n"},
		{"it tries to sync again, and takes that for good", "    if synced is Err:\n        log.good = false\n", "    if synced is Err:\n        if log.file.sync() is Ok:\n            return Ok\n        log.good = false\n"},
		{"it goes on after a write that failed", "    if written is Err:\n        log.good = false\n        return written\n", "    if written is Err:\n        again = log.file.write(line)\n        if again is Err:\n            return again\n"},
		{"it leaves a part of a record", "        try file.truncate(end)\n        try file.sync()\n", "        try file.sync()\n"},
		{"it cuts off too much", "        try file.truncate(end)\n", "        try file.truncate(0)\n"},
		{"it writes over what is there", "    return fs.openToAppend(name)\n", "    return fs.openToEdit(name)\n"},
		{"it empties the file", "    return fs.openToAppend(name)\n", "    return fs.create(name)\n"},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{"spec.sa": good["spec.sa"], "log.sa": strings.Replace(good["log.sa"], c.old, c.new, 1)}
			if c.old != "" && files["log.sa"] == good["log.sa"] {
				t.Fatal("this changes nothing")
			}
			r := check(t, files)
			if r.OK != (c.old == "") {
				t.Errorf("%v", r.Diagnostics)
			}
			for _, d := range r.Diagnostics {
				if d.Code != "unproved" && d.Code != "too-much" {
					t.Errorf("refused for another reason: %v", d)
				}
			}
		})
	}
}
