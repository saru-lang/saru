package std

import (
	_ "embed"
	"fmt"
	"io/fs"
	"strconv"
	"strings"
)

// The functions of the library that need more steps than a check gives to anybody else:
// the module, the most that all proofs of the function may take, and its name. The list
// only gets shorter and its numbers smaller, and it goes when it is empty. Nothing is
// trusted by it: the search goes on for longer, and the kernel checks what it finds.
//
//go:embed over.txt
var overText string

// OverFile is where the list lies in the directory of the library.
const OverFile = "over.txt"

// Allowance is how many steps a function of a module may take.
type Allowance struct {
	Module, Fn string
	Most       int
}

// Allowances gives the list of the library that Module reads, which is empty for one in
// SARU_STD that has none.
func Allowances() ([]Allowance, error) {
	if Embedded() {
		return allowancesIn(overText)
	}
	text, err := fs.ReadFile(source(), OverFile)
	if err != nil {
		return nil, nil
	}
	return allowancesIn(string(text))
}

func allowancesIn(text string) (out []Allowance, err error) {
	for line := range strings.Lines(text) {
		parts := strings.SplitN(strings.TrimSpace(line), " ", 3)
		if len(parts) != 3 {
			return nil, fmt.Errorf("%s: %q has no module, number and function", OverFile, line)
		}
		most, err := strconv.Atoi(parts[1])
		if err != nil {
			return nil, fmt.Errorf("%s: %w", OverFile, err)
		}
		out = append(out, Allowance{parts[0], parts[2], most})
	}
	return out, nil
}
