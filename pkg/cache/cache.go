// Package cache is the one place where a person's checks and builds keep what
// they can use again, whichever package or worktree they are for.
package cache

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"time"
)

const (
	// Unused is how long something stays that nobody asks for.
	Unused    = 30 * 24 * time.Hour
	trimEvery = 24 * time.Hour
)

// Dir gives the directory, which is SARU_CACHE if that is set.
func Dir() (string, error) {
	if dir := os.Getenv("SARU_CACHE"); dir != "" {
		return filepath.Abs(dir)
	}
	dir, err := os.UserCacheDir()
	if err != nil {
		return "", fmt.Errorf("there is no place for the cache, so SARU_CACHE has to name one: %w", err)
	}
	return filepath.Join(dir, "saru"), nil
}

// Proofs and Programs are the parts of the cache that Trim looks after.
func Proofs(dir string) string   { return filepath.Join(dir, "proofs") }
func Programs(dir string) string { return filepath.Join(dir, "programs") }

// Trim removes the files that nobody has used for long. It does so once a day
// and else returns at once. The time of a file is when it was last used.
func Trim(dir string, now time.Time) error {
	stamp := filepath.Join(dir, "trimmed")
	if at, err := os.Stat(stamp); err == nil && now.Sub(at.ModTime()).Abs() < trimEvery {
		return nil
	}
	if err := errors.Join(os.MkdirAll(dir, 0o755), os.WriteFile(stamp, nil, 0o644), os.Chtimes(stamp, now, now)); err != nil {
		return err
	}
	for _, part := range []string{Proofs(dir), Programs(dir)} {
		err := filepath.WalkDir(part, func(path string, d fs.DirEntry, err error) error {
			if err != nil || !d.Type().IsRegular() {
				return gone(err)
			}
			if at, err := d.Info(); err != nil {
				return gone(err)
			} else if now.Sub(at.ModTime()) < Unused {
				return nil
			}
			return gone(os.Remove(path))
		})
		if err != nil {
			return err
		}
	}
	return nil
}

// gone forgives that a file is not there, because another check may trim too.
func gone(err error) error {
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	return err
}
