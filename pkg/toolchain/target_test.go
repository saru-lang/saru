package toolchain

import (
	"os"
	"runtime"
	"testing"

	"github.com/saru-lang/saru/pkg/arm64"
	"github.com/saru-lang/saru/pkg/ir"
	"github.com/saru-lang/saru/pkg/x86"
)

// tested gives the target whose programs a test runs. This is the machine at
// hand, or what SARU_TEST_TARGET names when something here can run its programs,
// as an emulator can.
func tested(t *testing.T) string {
	t.Helper()
	if target := os.Getenv("SARU_TEST_TARGET"); target != "" {
		return target
	}
	hosted(t)
	return Host()
}

// targets lists the systems that a test makes programs for. Most of the time of these
// tests goes into that, so on a machine where somebody waits it is only the one whose
// programs run there. CI makes them for all, in the jobs of one system: what is made
// for a system does not depend on where, so OWN_TARGET spares the others that.
func targets(t *testing.T) []string {
	t.Helper()
	if os.Getenv("CI") != "" && os.Getenv("OWN_TARGET") == "" {
		return Targets
	}
	return []string{tested(t)}
}

// hosted skips a test where no target is the machine at hand.
func hosted(t *testing.T) {
	t.Helper()
	if runtime.GOARCH != "arm64" && (runtime.GOARCH != "amd64" || runtime.GOOS != "linux") {
		t.Skip("no programs are made for this machine")
	}
}

// limits says what loops the processor of a target can run in vectors.
func limits(target string) ir.Limits {
	if target == LinuxX86 {
		return x86.Traits.Limits
	}
	return arm64.Traits.Limits
}
