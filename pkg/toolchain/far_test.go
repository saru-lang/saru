package toolchain

import (
	"testing"

	"github.com/saru-lang/saru/pkg/arm64"
)

// Most places of a large program are too far away for some instructions of
// ARM64. With a smaller reach that is so in small programs as well.
func TestFarPlacesAreReached(t *testing.T) {
	whole := arm64.Reach
	arm64.Reach = 1 << 7
	defer func() { arm64.Reach = whole }()
	t.Run("texts", TestSealsAreThoseOfGo)
	t.Run("tasks", TestTasks)
	t.Run("profile", TestPerfFindsTheSlowLine)
}
