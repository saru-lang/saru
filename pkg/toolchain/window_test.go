package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/saru-lang/saru/pkg/core"
	"github.com/saru-lang/saru/pkg/frontend"
	"github.com/saru-lang/saru/pkg/native"
	"github.com/saru-lang/saru/std"
)

// unseen keeps the windows of a test off the screen and its program behind the others, so that whoever
// works on this Mac sees nothing of it and keeps the keyboard. The tests post their own events. Where
// nobody works, as in CI, the windows are shown.
const unseen = `
extern fn method(class: int, name: int) -> int:
    macos-arm64 = "class_getInstanceMethod" in "/usr/lib/libobjc.A.dylib"
extern fn body(class: int, name: int) -> int:
    macos-arm64 = "class_getMethodImplementation" in "/usr/lib/libobjc.A.dylib"
extern fn become(method: int, body: int) -> int:
    macos-arm64 = "method_setImplementation" in "/usr/lib/libobjc.A.dylib"

fn replace(class: int, message: bytes, by: bytes):
    require len(message) > 0 and message[len(message) - 1] == 0
    require len(by) > 0 and by[len(by) - 1] == 0
    _ = become(method(class, objc.name(message)), body(class, objc.name(by)))

fn stayUnseen():
    replace(objc.class("NSWindow\0"), "makeKeyAndOrderFront:\0", "orderOut:\0")
    replace(objc.class("NSApplication\0"), "activateIgnoringOtherApps:\0", "isActive\0")
    replace(objc.class("NSApplication\0"), "setActivationPolicy:\0", "isActive\0")
`

const windows = `
use std::image
use std::image::color
use std::internal::objc
use std::time
use std::window

extern fn pressed(source: int, key: int, down: bool) -> int:
    macos-arm64 = "CGEventCreateKeyboardEvent" in "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"
extern fn hold(event: int, flags: int):
    macos-arm64 = "CGEventSetFlags" in "/System/Library/Frameworks/CoreGraphics.framework/CoreGraphics"
extern fn release(object: int):
    macos-arm64 = "CFRelease" in "/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation"
extern fn mouse(class: int, name: int, kind: int, flags: int, window: int, context: int, number: int, clicks: int, x: f64, y: f64, time: f64, pressure: f64) -> int:
    macos-arm64 = "objc_msgSend" in "/usr/lib/libobjc.A.dylib"

fn app() -> int:
    return objc.send(objc.class("NSApplication\0"), "sharedApplication\0", 0, 0, 0, 0)

fn post(e: int):
    _ = objc.send(app(), "postEvent:atStart:\0", e, 0, 0, 0)

fn press(key: int, flags: int):
    for i in range(2):
        e = pressed(0, key, i == 0)
        hold(e, flags)
        post(objc.send(objc.class("NSEvent\0"), "eventWithCGEvent:\0", e, 0, 0, 0))
        release(e)

fn point(window: int, kind: int, x: f64, y: f64):
    post(mouse(objc.class("NSEvent\0"), objc.name("mouseEventWithType:location:modifierFlags:timestamp:windowNumber:context:eventNumber:clickCount:pressure:\0"), kind, 0x20000, window, 0, 0, 1, x, y, 0.0, 0.0))

fn say(mut out: bytes, what: bytes, a: int, b: int):
    out.append(what)
    out.push(' ')
    out.append(a.decimal())
    out.push(' ')
    out.append(b.decimal())
    out.push(';')

fn whole(x: f64) -> int:
    n = f64.trunc(x)
    return n if 0 - 100000 < n and n < 100000 else 0

fn tell(mut out: bytes, e: window.Event, first: int):
    if e.window != first:
        out.append("other ")
    match e.action:
        case Closing:
            say(mut out, "closing", 0, 0)
        case Resized(width, height):
            say(mut out, "size", width, height)
        case KeyDown(key, held, _):
            say(mut out, "down", codeOf(key), 1 if held.shift else 0)
        case KeyUp(key, held):
            say(mut out, "up", codeOf(key), 1 if held.shift else 0)
        case Typed(text):
            say(mut out, text, 0, 0)
        case Moved(x, y):
            say(mut out, "moved", whole(x), whole(y))
        case ButtonDown(_, x, y, _):
            say(mut out, "press", whole(x), whole(y))
        case ButtonUp(_, x, y, _):
            say(mut out, "let go", whole(x), whole(y))
        case Scrolled(_, _):
            say(mut out, "scrolled", 0, 0)

fn codeOf(k: window.Key) -> int:
    match k:
        case Symbol(code):
            return code
        case Function(number):
            return 1000 + number
        case Enter:
            return 13
        case Left:
            return 2000
        case _:
            return 0

impl main(n: int) -> bytes:
    mut out: bytes = []
    if n == 1:
        stayUnseen()
    other = spawn begins()
    r = other.wait()
    if r != 2:
        say(mut out, "a coroutine has windows", r, 0)
    match window.openScreen():
        case Err(why):
            if why is NoScreen:
                out.append("no screen")
            return out
        case Ok(got):
            mut screen = got
            w = screen.open("One", 300, 200)
            again = screen.open("Two", 100, 100)
            id = w.id()
            w.setTitle("Another")
            w.show(image.Image.new(30, 20, color.Color(1, 2, 3, 255)))
            o = objc.send(app(), "windowWithWindowNumber:\0", id, 0, 0, 0)
            say(mut out, objc.read(objc.send(o, "title\0", 0, 0, 0, 0)), w.width(), w.height())
            press(0, 0)
            press(0, 0x20000)
            press(36, 0)
            press(123, 0)
            press(120, 0)
            press(8, 0x100000)
            point(id, 1, 10.0, 150.0)
            point(id, 2, 11.0, 150.0)
            point(id, 5, 20.0, 0.0 - 5.0)
            for _ in range(200):
                e = screen.next(100 * time.millisecond)
                if e is None:
                    break
                tell(mut out, e.value, again.id() if e.value.action is KeyDown or e.value.action is KeyUp or e.value.action is Typed else id)
            _ = objc.sendFloats(o, "setContentSize:\0", 0, 0, 0, 400.0, 250.0, 0.0, 0.0)
            _ = objc.send(objc.send(o, "standardWindowButton:\0", 0, 0, 0, 0), "performClick:\0", 0, 0, 0, 0)
            for _ in range(200):
                e = screen.next(100 * time.millisecond)
                if e is None:
                    break
                if not (e.value.action is Moved):
                    tell(mut out, e.value, id)
    return out

fn begins() -> int:
    match window.openScreen():
        case Ok(_):
            return 1
        case Err(why):
            return 2 if why is NotMain or why is NoScreen else 3
` + unseen

// A window tells of the keys, the mouse, its size and the button that closes it,
// and only main can have one.
func TestWindows(t *testing.T) {
	t.Parallel()
	files := map[string]string{"a.sa": windows, "spec.sa": "fn main(n: int) -> bytes:\n    ensure true\n"}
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
		t.Skip("there are windows on macOS alone")
	}
	exe := filepath.Join(t.TempDir(), "main")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	const want = "Another 300 200;down 97 0;a 0 0;up 97 0;down 97 1;A 0 0;up 97 1;down 13 0;up 13 0;down 2000 0;up 2000 0;" +
		"down 1002 0;up 1002 0;down 99 0;up 99 0;press 10 50;let go 11 50;closing 0 0;size 400 250;"
	out, err := output(t, exe, showsWindows())
	if strings.TrimSpace(out) == "no screen" {
		t.Skip("nobody is logged in here")
	}
	if err != nil || strings.TrimSpace(out) != want {
		t.Errorf("got %s, %v", out, err)
	}
}

// showsWindows is the argument for a program with windows: 1 if they stay unseen.
func showsWindows() string {
	if os.Getenv("CI") != "" {
		return "2"
	}
	return "1"
}
