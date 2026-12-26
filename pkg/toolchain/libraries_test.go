package toolchain

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

const libraries = `
type Rect(x: float, y: float, width: float, height: float)
type Point(x: float, y: float)

extern fn grown(x: float, y: float, w: float, h: float, dx: float, dy: float) -> Rect:
    macos-arm64 = "CGRectInset" in "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"
extern fn turned(x: float, y: float, by: view List[float]) -> Point:
    macos-arm64 = "CGPointApplyAffineTransform" in "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"
extern fn mainThread() -> u32:
    macos-arm64 = "pthread_main_np" in "/usr/lib/libSystem.B.dylib"
extern fn power(x: float, y: float) -> float:
    macos-arm64 = "pow" in "/usr/lib/libSystem.B.dylib"
extern fn scaled(x: float, n: int) -> float:
    macos-arm64 = "ldexp" in "/usr/lib/libSystem.B.dylib"
extern fn sevens(mut to: view List[u32], n: int, by: int):
    macos-arm64 = "memset" in "/usr/lib/libSystem.B.dylib"
extern fn swapped(n: int) -> u32:
    macos-arm64 = "htonl" in "/usr/lib/libSystem.B.dylib"
extern fn meet(x: float, y: float, w: float, h: float, x2: float, y2: float, w2: float, h2: float) -> bool:
    macos-arm64 = "CGRectIntersectsRect" in "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"
extern fn right(x: float, y: float, w: float, h: float) -> float:
    macos-arm64 = "CGRectGetMaxX" in "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"
extern fn class(name: Bytes) -> int:
    macos-arm64 = "objc_getClass" in "/usr/lib/libobjc.A.dylib"
extern fn method(name: Bytes) -> int:
    macos-arm64 = "sel_registerName" in "/usr/lib/libobjc.A.dylib"
extern fn sendText(to: int, name: int, text: Bytes) -> int:
    macos-arm64 = "objc_msgSend" in "/usr/lib/libobjc.A.dylib"
extern fn sendFloat(to: int, name: int, x: float) -> int:
    macos-arm64 = "objc_msgSend" in "/usr/lib/libobjc.A.dylib"
extern fn givesFloat(to: int, name: int) -> float:
    macos-arm64 = "objc_msgSend" in "/usr/lib/libobjc.A.dylib"
extern fn send(to: int, name: int) -> int:
    macos-arm64 = "objc_msgSend" in "/usr/lib/libobjc.A.dylib"
extern fn pool() -> int:
    macos-arm64 = "objc_autoreleasePoolPush" in "/usr/lib/libobjc.A.dylib"
extern fn drain(pool: int):
    macos-arm64 = "objc_autoreleasePoolPop" in "/usr/lib/libobjc.A.dylib"

fn calls(n: int) -> int:
    if n < 0 or n > 1000:
        return 0
    k = float(n)
    if power(k, 2.0) != k * k or scaled(k, 3) != k * 8.0:
        return 1
    mut words: List[u32] = [1, 2, 3]
    sevens(mut words, 7, 8)
    if words[0] != 0x07070707 or words[1] != 0x07070707 or words[2] != 3:
        return 2
    if not meet(0.0, 0.0, k + 1.0, 5.0, k, 4.0, 9.0, 9.0) or meet(0.0, 0.0, k, 5.0, k + 1.0, 4.0, 9.0, 9.0):
        return 3
    if swapped(3) != 0x03000000:
        return 8
    if right(k, 100.0, 2.5, 200.0) != k + 2.5:
        return 4
    r = grown(k, 1.0, 10.0, 20.0, 0.0 - 1.0, 2.0)
    if r != Rect(k - 1.0, 3.0, 12.0, 16.0):
        return 9
    p = turned(k, 2.0, [0.0, 1.0, 1.0, 0.0, 5.0, 0.0])
    if p != Point(7.0, k):
        return 10
    room = pool()
    text = sendText(class("NSString\0"), method("stringWithUTF8String:\0"), "four\0")
    if send(text, method("length\0")) != 4:
        return 5
    number = sendFloat(class("NSNumber\0"), method("numberWithDouble:\0"), k + 0.25)
    if givesFloat(number, method("doubleValue\0")) != k + 0.25:
        return 6
    drain(room)
    return 7
`

const elsewhere = `
fn elsewhere(out: Sender[int]) -> int:
    for i in range(100):
        _ = out.send(7 if mainThread() == 0 and calls(i) == 7 else 12)
    return 1
`

// A library gets floats, numbers and lists where C has them, on the stack of the
// thread, and what the caller keeps in registers is still there afterwards. The
// thread that began the program belongs to main alone.
func TestLibraries(t *testing.T) {
	t.Parallel()
	if tested(t) != MacOS {
		t.Skip("only programs for macOS use dynamic libraries")
	}
	for name, body := range map[string]string{
		"alone": `
    mut good = 7
    for i in range(200):
        x = float(i) * 1.5
        if calls(i) != 7 or x != float(i) * 1.5:
            good = i
    return good
`,
		"coroutines": `
    mut ts: List[Coroutine[int]] = []
    for i in range(200):
        ts.push(spawn calls(i))
    mut good = 7
    for _ in range(len(ts)):
        r = ts.pop().wait()
        if r != 7:
            good = r
        if mainThread() != 1:
            good = 11
    return good
`,
		"channels": `
    out, inbox = channel[int](4)
    first = spawn elsewhere(out)
    second = spawn elsewhere(out)
    out.close()
    mut good = 7
    for x in inbox:
        if x != 7 or mainThread() != 1:
            good = x + 100
    _ = first.wait()
    _ = second.wait()
    return good
`,
	} {
		files := map[string]string{"a.sa": libraries + elsewhere + "impl main(n: int) -> int:" + body, "spec.sa": "fn main(n: int) -> int:\n    ensure true\n"}
		prog, d := frontend.Load(&frontend.Package{Std: true, Path: "std/odd", Files: files}, std.Module)
		if d != nil {
			t.Fatal(d)
		}
		code, err := executable(prog, prog.Fn("main"), native.Options{CheckMemory: true, Target: core.MacOS})
		if err != nil {
			t.Fatal(err)
		}
		exe := filepath.Join(t.TempDir(), "main")
		if err := writeProgram(exe, code); err != nil {
			t.Fatal(err)
		}
		if out, err := output(t, exe, "1"); err != nil || strings.TrimSpace(out) != "7" {
			t.Errorf("%s: %q, %v", name, out, err)
		}
	}
}
