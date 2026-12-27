package pkg

import (
	"testing"
	"testing/fstest"
)

func TestSearchIsNamedByItsSources(t *testing.T) {
	t.Parallel()
	of := func(path, text string) string {
		files := fstest.MapFS{"prover/search.go": {Data: []byte("package prover")}}
		files[path] = &fstest.MapFile{Data: []byte(text)}
		return digest(files)
	}
	const search, test = "prover/search.go", "prover/search_test.go"
	if of(search, "package prover") == of(search, "package prover // more") {
		t.Error("another search has the same name")
	}
	if of(test, "package prover") != of(test, "package prover // more") {
		t.Error("a test changes the name of the search")
	}
	for _, part := range []string{"kernel/check.go", "prover/search.go", "verify/job.go"} {
		if _, err := sources.Open(part); err != nil {
			t.Error(err)
		}
	}
}
