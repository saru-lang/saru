// Package pkg knows the sources of the packages that search for proofs.
package pkg

import (
	"crypto/sha256"
	"embed"
	"fmt"
	"io/fs"
	"strings"
	"sync"
)

//go:embed kernel/*.go prover/*.go verify/*.go
var sources embed.FS

// Search names the search for proofs. The same claim takes as many steps in each search of
// one name, and another version of saru may need more or fewer.
var Search = sync.OnceValue(func() string { return digest(sources) })

func digest(sources fs.FS) string {
	h := sha256.New()
	err := fs.WalkDir(sources, ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || strings.HasSuffix(path, "_test.go") {
			return err
		}
		text, err := fs.ReadFile(sources, path)
		fmt.Fprintln(h, path, len(text))
		h.Write(text)
		return err
	})
	if err != nil {
		panic(err) // what is within the program can be read
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}
