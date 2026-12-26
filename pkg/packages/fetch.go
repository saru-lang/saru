package packages

import (
	"errors"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
)

// store is where this machine keeps the packages that it has fetched.
func store() (string, error) {
	if dir := os.Getenv("SARU_PACKAGES"); dir != "" {
		return dir, nil
	}
	dir, err := os.UserCacheDir()
	return filepath.Join(dir, "saru", "packages"), err
}

// git runs git in a directory. It never asks for a password, because an agent
// could not give one; the keys and helpers that the user has set up do work.
func git(dir string, args ...string) (string, error) {
	c := exec.Command("git", args...)
	c.Dir = dir
	c.Env = append(os.Environ(), "GIT_TERMINAL_PROMPT=0", "GIT_LFS_SKIP_SMUDGE=1")
	var told strings.Builder
	c.Stderr = &told
	out, err := c.Output()
	if errors.Is(err, exec.ErrNotFound) {
		return "", errors.New("fetching a package needs git")
	}
	if err != nil {
		return "", fmt.Errorf("git %s: %s", args[0], strings.TrimSpace(told.String()))
	}
	return string(out), nil
}

// fetch gives a package from the store, where it puts it first if need be. If
// a digest is given, the package has it.
func fetch(n Need, digest string) (*source, error) {
	if n.local() {
		return nil, errors.New("a path is not fetched")
	}
	at, err := store()
	if err != nil {
		return nil, err
	}
	dir := filepath.Join(at, filepath.FromSlash(apart(n.Source))+"@"+n.Version)
	if s, err := read(dir); err == nil && (digest == "" || s.digest() == digest) {
		return s, nil
	}
	// What is there may be damaged, so it is fetched again.
	if err := os.RemoveAll(dir); err != nil {
		return nil, err
	}
	if err := download(n, dir); err != nil {
		return nil, err
	}
	s, err := read(dir)
	if err == nil && digest != "" && s.digest() != digest {
		return nil, changed(n, s)
	}
	return s, err
}

// apart marks capital letters, because most disks here take two names that
// differ in nothing else for one, and git servers do not.
func apart(source string) string {
	var out strings.Builder
	for _, r := range source {
		if 'A' <= r && r <= 'Z' {
			out.WriteByte('!')
			r += 'a' - 'A'
		}
		out.WriteRune(r)
	}
	return out.String()
}

func download(n Need, dir string) error {
	if err := os.MkdirAll(filepath.Dir(dir), 0o755); err != nil {
		return err
	}
	tmp, err := os.MkdirTemp(filepath.Dir(dir), ".fetch")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmp)
	work, clean := filepath.Join(tmp, "work"), filepath.Join(tmp, "clean")
	if _, err := git(tmp, "init", "--quiet", "--template=", work); err != nil {
		return err
	}
	if _, err := git(work, "fetch", "--quiet", "--depth=1", "--no-tags", "https://"+n.Source, "refs/tags/v"+n.Version); err != nil {
		return err
	}
	if _, err := git(work, "-c", "core.symlinks=false", "-c", "core.autocrlf=false", "checkout", "--quiet", "FETCH_HEAD"); err != nil {
		return err
	}
	s, err := read(work)
	if err != nil {
		return err
	}
	// Only sources are kept.
	files := map[string]string{}
	maps.Copy(files, s.files)
	maps.Copy(files, s.data)
	if s.text != "" {
		files[Manifest] = s.text
	}
	for name, text := range files {
		file := filepath.Join(clean, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(file, []byte(text), 0o644); err != nil {
			return err
		}
	}
	if err := os.Rename(clean, dir); err != nil {
		if _, there := os.Stat(dir); there == nil {
			return nil // somebody else was faster
		}
		return err
	}
	return nil
}

// released gives the versions among the tags of a repository, the newest last.
func released(source string) ([]string, error) {
	out, err := git(os.TempDir(), "ls-remote", "--tags", "--refs", "https://"+source)
	if err != nil {
		return nil, err
	}
	var all []string
	for _, line := range strings.Split(out, "\n") {
		if _, tag, _ := strings.Cut(line, "refs/tags/v"); versions.MatchString(tag) {
			all = append(all, tag)
		}
	}
	if len(all) == 0 {
		return nil, fmt.Errorf("%s has no version: a version is a git tag such as v1.0.0", source)
	}
	slices.SortFunc(all, Compare)
	return all, nil
}

func newest(source string) (string, error) {
	all, err := released(source)
	if err != nil {
		return "", err
	}
	return all[len(all)-1], nil
}
