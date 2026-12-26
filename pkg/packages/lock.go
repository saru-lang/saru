package packages

import (
	"cmp"
	"errors"
	"fmt"
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// Lock is the file that has the digest of every package from elsewhere that
// the package at hand needs, directly or not. Only Plan.Write writes it. formerLock
// was that file before Saru 0.4.0.
const (
	Lock       = "saru.lock"
	formerLock = "saru.sum"
)

// readLock gives the digests in dir, each by source@version.
func readLock(dir string) (map[string]string, error) {
	out := map[string]string{}
	b, err := os.ReadFile(filepath.Join(dir, Lock))
	if errors.Is(err, fs.ErrNotExist) {
		// Without this, somebody would have the digests made anew.
		if _, err := os.Stat(filepath.Join(dir, formerLock)); err == nil {
			return nil, fmt.Errorf("%s has taken the place of %s, with the same lines: rename it", Lock, formerLock)
		}
		return out, nil
	}
	if err != nil {
		return nil, err
	}
	for i, line := range strings.Split(string(b), "\n") {
		f := strings.Fields(line)
		if len(f) == 0 {
			continue
		}
		fail := func(why string) error { return fmt.Errorf("%s:%d: %s", Lock, i+1, why) }
		if len(f) != 3 || !sources.MatchString(f[0]) || !versions.MatchString(f[1]) || !digests.MatchString(f[2]) {
			return nil, fail("a line is SOURCE VERSION DIGEST")
		}
		id := f[0] + "@" + f[1]
		if _, there := out[id]; there {
			return nil, fail(f[0] + " " + f[1] + " is given twice")
		}
		out[id] = f[2]
	}
	return out, nil
}

// writeLock replaces the digests in dir. There is no file if there are none.
func writeLock(dir string, sums map[string]string) error {
	file := filepath.Join(dir, Lock)
	if len(sums) == 0 {
		if err := os.Remove(file); !errors.Is(err, fs.ErrNotExist) {
			return err
		}
		return nil
	}
	ids := slices.SortedFunc(maps.Keys(sums), func(a, b string) int {
		s, v, _ := strings.Cut(a, "@")
		t, w, _ := strings.Cut(b, "@")
		return cmp.Or(strings.Compare(s, t), Compare(v, w))
	})
	var out strings.Builder
	for _, id := range ids {
		source, version, _ := strings.Cut(id, "@")
		fmt.Fprintf(&out, "%s %s %s\n", source, version, sums[id])
	}
	return os.WriteFile(file, []byte(out.String()), 0o644)
}
