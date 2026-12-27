// Command stddocs reads what the modules of the standard library offer to programs
// and writes it for the web site, as library.json for its pages and names.json for
// its table of all names.
//
//	go run ./cmd/stddocs DIR
//	go run ./cmd/stddocs -renamed 0.4.0    # the table for the release notes
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"unicode"

	"github.com/saru-lang/saru/pkg/frontend"
)

type word = frontend.Word

func main() {
	if len(os.Args) == 3 && os.Args[1] == "-renamed" {
		fmt.Print(changed(os.Args[2]))
		return
	}
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: stddocs DIR, or stddocs -renamed RELEASE")
		os.Exit(2)
	}
	if err := write(os.Args[1]); err != nil {
		fmt.Fprintln(os.Stderr, "stddocs:", err)
		os.Exit(1)
	}
}

func write(dir string) error {
	all, err := modules()
	if err != nil {
		return err
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	for name, v := range map[string]any{"library.json": all, "names.json": names(all)} {
		var out bytes.Buffer
		e := json.NewEncoder(&out)
		e.SetEscapeHTML(false)
		if err := e.Encode(v); err != nil {
			return err
		}
		if err := os.WriteFile(filepath.Join(dir, name), out.Bytes(), 0o644); err != nil {
			return err
		}
	}
	return nil
}

func quoted(s string) []byte {
	var out bytes.Buffer
	e := json.NewEncoder(&out)
	e.SetEscapeHTML(false)
	e.Encode(s) // a string has a form in JSON
	return bytes.TrimSpace(out.Bytes())
}

// Name is a row of the table of all names.
type Name struct {
	Name   string `json:"name"` // with that of its type
	Word   string `json:"word"` // the first word of what follows the type
	Kind   string `json:"kind"` // of an Item, or idea for what only promises and proofs can use
	Module string `json:"module"`
	ID     string `json:"id"`
	Line   int    `json:"line"`
	Sig    string `json:"sig"`
	Gives  string `json:"gives"`
	Was    string `json:"was"` // what it was called before, if something else
}

func names(all []*Module) []Name {
	out := []Name{}
	for _, m := range all {
		each(m.Items, func(i *Item) {
			n := Name{Name: i.Name, Word: firstWord(i.Name), Kind: i.Kind, Module: m.Name, ID: i.ID, Line: i.Line, Sig: plain(i.Sig), Gives: plain(i.Gives)}
			if i.Proof && i.Kind != aLaw {
				n.Kind = "idea"
			}
			if i.Kind == aCase {
				n.Gives = i.Of
			} else if i.Of != "" {
				n.Name = i.Of + "." + i.Name
			}
			n.Was = before(m, i)
			out = append(out, n)
		})
	}
	return out
}

// firstWord gives format for formatRfc3339 and https for HTTPSServer.
func firstWord(name string) string {
	rs := []rune(name)
	end := 1
	if len(rs) > 1 && unicode.IsUpper(rs[0]) && unicode.IsUpper(rs[1]) {
		for end < len(rs) && unicode.IsUpper(rs[end]) {
			end++
		}
		if end < len(rs) && unicode.IsLower(rs[end]) {
			end--
		}
	} else {
		for end < len(rs) && !unicode.IsUpper(rs[end]) && rs[end] != '_' {
			end++
		}
	}
	return strings.ToLower(string(rs[:end]))
}
