package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/native"
)

// [spec: building/leaves-out-optimizations]
func TestBuildWithoutOptimizations(t *testing.T) {
	target := tested(t)
	dir := write(t, load(t, "../../examples/basics"))
	exe := filepath.Join(t.TempDir(), "sort")
	size := map[string]int{}
	for name, without := range map[string][]string{"none": nil, "one": {"renumber"}, "all": ir.Passes} {
		if r, err := Build(dir, "sort", exe, native.Options{Target: target, Without: without}); err != nil || !r.OK {
			t.Fatal(name, err, r)
		}
		if out, err := output(t, exe, "3", "1", "2"); strings.TrimSpace(out) != "1 2 3" || err != nil {
			t.Errorf("%s: %q, %v", name, out, err)
		}
		r, f, err := proved(dir, "sort")
		if err != nil {
			t.Fatal(err)
		}
		code, _, err := image(r.program, f, native.Options{Target: Linux, Without: without})
		if err != nil {
			t.Fatal(err)
		}
		size[name] = len(code)
	}
	if size["none"] == size["one"] || size["one"] == size["all"] {
		t.Errorf("optimizations were not left out: %v", size)
	}
	if _, err := Build(dir, "sort", exe, native.Options{Target: target, Without: []string{"thraed"}}); err == nil ||
		!strings.Contains(err.Error(), "thraed") || !strings.Contains(err.Error(), "thread") {
		t.Errorf("a name that is wrong gives %v", err)
	}
}
