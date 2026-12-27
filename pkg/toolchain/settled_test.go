package toolchain

import (
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/std"
)

// A program takes the proofs of the standard library at their word. Only those
// for particular types are looked at, as these may come with proofs of their own.
func TestProofsOfTheLibraryAreTakenAtTheirWord(t *testing.T) {
	t.Parallel()
	files := load(t, "../../bench/programs/ledger/saru")
	steps := func(shown bool) (settled, special, own int) {
		prog, d := frontend.Load(&frontend.Package{Files: files, Shown: shown}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		for _, f := range prog.Fns {
			switch {
			case !f.Proof || len(f.Body) == 0:
			case !core.Foreign(f.Pos.File):
				own++
			case strings.Contains(f.Name, "["):
				special++
			default:
				settled++
			}
		}
		return settled, special, own
	}
	all, special, own := steps(false)
	if all == 0 || special == 0 || own == 0 {
		t.Fatalf("there are %d, %d and %d proofs, so this shows nothing", all, special, own)
	}
	if settled, still, mine := steps(true); settled != 0 || still == 0 || mine != own {
		t.Errorf("%d proofs of the library, %d for particular types and %d of the package have steps", settled, still, mine)
	}
}
