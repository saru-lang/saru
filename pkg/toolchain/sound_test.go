package toolchain

import (
	"encoding/binary"
	"math"
	"path/filepath"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

const waves = `use std::encoding::binary
use std::sound

impl f(s: bytes) -> bytes:
    mut xs: List[f64] = []
    for i in range(len(s) // 8):
        invariant len(xs) == i
        xs.push(f64.ofBits(binary.readLittle64(s, 8 * i)))
    if len(xs) > 1000:
        return []
    return sound.encodeWave(xs, 44100)
`

func TestWaves(t *testing.T) {
	t.Parallel()
	samples := []float64{0, 1, -1, 0.5, -0.5, 2, -2, 1e300, math.Inf(-1), math.NaN(), 1e-9, -1e-9, 0.99999, -0.99999}
	levels := []int16{0, 32767, -32767, 16383, -16383, 32767, -32767, 32767, -32767, 0, 0, 0, 32766, -32766}
	var data []byte
	for _, x := range samples {
		data = binary.LittleEndian.AppendUint64(data, math.Float64bits(x))
	}
	size := uint32(2 * len(samples))
	want := binary.LittleEndian.AppendUint32([]byte("RIFF"), 36+size)
	want = binary.LittleEndian.AppendUint32(append(want, "WAVEfmt "...), 16)
	want = binary.LittleEndian.AppendUint16(want, 1)
	want = binary.LittleEndian.AppendUint16(want, 1)
	want = binary.LittleEndian.AppendUint32(want, 44100)
	want = binary.LittleEndian.AppendUint32(want, 88200)
	want = binary.LittleEndian.AppendUint16(want, 2)
	want = binary.LittleEndian.AppendUint16(want, 16)
	want = binary.LittleEndian.AppendUint32(append(want, "data"...), size)
	for _, n := range levels {
		want = binary.LittleEndian.AppendUint16(want, uint16(n))
	}
	alike(t, waves, data, want)
}

const sounds = `
use std::sound

fn why(r: Result[sound.Sound, sound.Problem]) -> bytes:
    match r:
        case Ok(_):
            return "ok".clone()
        case Err(w):
            return "not main".clone() if w is NotMain else "unreadable".clone() if w is Unreadable else "no sound".clone()

fn aside() -> bytes:
    return why(sound.open(sound.encodeWave([0.0], 8000)))

impl main(n: int) -> bytes:
    mut out: bytes = []
    mut quiet: List[f64] = []
    for i in range(8000):
        invariant len(quiet) == i
        quiet.push(0.0)
    s = sound.open(sound.encodeWave(quiet, 8000))
    if s is Ok:
        s.value.setRepeat(true)
        out.append("silent " if not s.value.isPlaying() else "playing ")
        s.value.play()
        s.value.pause()
        s.value.resume()
        s.value.stop()
        out.append("silent " if not s.value.isPlaying() else "playing ")
    out.append(why(s))
    out.push(' ')
    out.append(why(sound.open("no sound at all")))
    out.push(' ')
    other = spawn aside()
    out.append(other.wait())
    return out
`

// Whether it can be heard, no test says, and a machine of CI may have no speakers.
func TestSounds(t *testing.T) {
	t.Parallel()
	files := map[string]string{"a.sa": sounds, "spec.sa": "fn main(n: int) -> bytes:\n    ensure true\n"}
	prog, d := frontend.Load(&frontend.Package{Std: true, Path: "std/odd", Files: files}, std.Module)
	if d != nil {
		t.Fatal(d)
	}
	code, err := executable(prog, prog.Fn("main"), native.Options{CheckMemory: true, Target: core.MacOS})
	if err != nil {
		t.Fatal(err)
	}
	// The program is made on every system, so that a pull request finds what is wrong
	// in it: those are not tested on macOS.
	if tested(t) != MacOS {
		t.Skip("std::sound knows macOS alone")
	}
	exe := filepath.Join(t.TempDir(), "main")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	if out, err := output(t, exe, "1"); err != nil || out != "silent silent ok unreadable not main" {
		t.Errorf("got %q, %v", out, err)
	}
}
