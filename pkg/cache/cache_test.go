package cache

import (
	"os"
	"path/filepath"
	"testing"
	"time"
)

func TestTrimRemovesWhatIsUnused(t *testing.T) {
	dir, now := t.TempDir(), time.Now()
	put := func(age time.Duration, path ...string) string {
		file := filepath.Join(append([]string{dir}, path...)...)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, nil, 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(file, now.Add(-age), now.Add(-age)); err != nil {
			t.Fatal(err)
		}
		return file
	}
	there := func(file string, want bool) {
		t.Helper()
		if _, err := os.Stat(file); (err == nil) != want {
			t.Errorf("%s: is there: %v, want %v", file, err == nil, want)
		}
	}
	trim := func(at time.Time) {
		t.Helper()
		if err := Trim(dir, at); err != nil {
			t.Fatal(err)
		}
	}
	old, program := put(Unused+time.Hour, "proofs", "own", "00", "a"), put(Unused+time.Hour, "programs", "a")
	used, fetched := put(Unused-time.Hour, "proofs", "own", "00", "b"), put(Unused+time.Hour, "packages", "a")
	trim(now)
	there(old, false)
	there(program, false)
	there(used, true)
	there(fetched, true)
	trim(now.Add(trimEvery - time.Minute))
	there(used, true)
	trim(now.Add(trimEvery + time.Minute))
	there(used, false)
}

func TestDirIsAbsolute(t *testing.T) {
	t.Setenv("SARU_CACHE", "here")
	if dir, err := Dir(); err != nil || !filepath.IsAbs(dir) {
		t.Error(dir, err)
	}
}
