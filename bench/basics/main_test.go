package main

import (
	"os/exec"
	"runtime"
	"testing"
)

// All programs have to do the same work, which their checksums tell. Nothing is measured.
func TestChecksums(t *testing.T) {
	compiler := "clang++"
	if runtime.GOOS == "linux" {
		// clang 18 of Ubuntu 24.04 finds no std::expected in the library of g++ there.
		compiler = "g++"
	}
	t.Setenv("CXX", compiler)
	for _, name := range []string{"rustc", compiler} {
		if _, err := exec.LookPath(name); err != nil {
			t.Skip(err)
		}
	}
	t.Chdir("../..")
	dir := t.TempDir()
	if err := build(dir, 2); err != nil {
		t.Fatal(err)
	}
	tasks, err := choose(nil)
	if err != nil {
		t.Fatal(err)
	}
	for l, name := range names {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			for _, task := range tasks {
				if _, err := task.run(dir, l, 1); err != nil {
					t.Error(err)
				}
			}
		})
	}
}
