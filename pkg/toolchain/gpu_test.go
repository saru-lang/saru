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

const drawing = `
use std::gpu
use std::image
use std::internal::objc
use std::time
use std::window

const source = "#include <metal_stdlib>\nusing namespace metal;\nvertex float4 place(uint i [[vertex_id]], const device packed_float2 *at [[buffer(0)]], constant float4 *extra [[buffer(1)]]) { return float4(float2(at[i]) + extra[1].xy, 0, 1); }\nfragment float4 paint(constant float4 *extra [[buffer(1)]]) { return extra[0]; }\n"

fn show(mut out: bytes, p: image.Image, x: int, y: int):
    if p.has(x, y):
        c = p.at(x, y)
        for n in range(4):
            v = c.red if n == 0 else c.green if n == 1 else c.blue if n == 2 else c.opacity
            out.append(v.decimal())
            out.push(' ')
        out.push(';')

fn lines(mut out: bytes, r: Result[Void, gpu.Problem]):
    match r:
        case Ok:
            out.append("ok")
        case Err(why):
            match why:
                case NoGpu:
                    out.append("no gpu")
                case NotMain:
                    out.append("not main")
                case NoRoom:
                    out.append("no room")
                case BadShader(text):
                    out.append("bad ")
                    out.append(text)
    out.push('\n')

fn wrong(g: gpu.Gpu, text: bytes, vertex: bytes) -> Result[Void, gpu.Problem]:
    _ = try g.newShader(text, vertex, "paint")
    return Ok

fn draws(mut out: bytes) -> Result[Void, gpu.Problem]:
    g = try gpu.open()
    s = try g.newShader(source, "place", "paint")
    v = try g.newVertices(gpu.encodeFloats([-0.5, -0.5, 0.5, -0.5, 0.0, 0.5, -1.0, -1.0, 1.0, -1.0, -1.0, 1.0]), 8)
    canvas = try g.newCanvas(64, 48)
    match move canvas.newFrame(gpu.Color(0.0, 0.0, 1.0, 1.0)):
        case Some(got):
            mut f = got
            f.setData(gpu.encodeFloats([1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]))
            f.draw(s, v, 0, 3)
            f.submit()
        case None:
            pass
    p = canvas.toImage()
    show(mut out, p, 32, 24)
    show(mut out, p, 2, 2)
    show(mut out, p, 2, 46)
    match move canvas.newFrame(gpu.Color(1.0, 1.0, 1.0, 1.0)):
        case Some(got):
            mut f = got
            f.setData(gpu.encodeFloats([0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]))
            f.draw(s, v, 3, 3)
            f.submit()
        case None:
            pass
    q = canvas.toImage()
    show(mut out, q, 2, 46)
    show(mut out, q, 60, 2)
    match move canvas.newFrame(gpu.Color(0.0, 0.0, 1.0, 1.0)):
        case Some(got):
            mut f = got
            f.setData(gpu.encodeFloats([1.0, 0.0, 0.0, 0.2, 0.0, 0.0, 0.0, 0.0]))
            f.draw(s, v, 0, 3)
            f.submit()
        case None:
            pass
    show(mut out, canvas.toImage(), 32, 24)
    # One that is given up changes nothing.
    _ = canvas.newFrame(gpu.Color(0.0, 0.0, 0.0, 1.0))
    lines(mut out, wrong(g, source, "nowhere"))
    lines(mut out, wrong(g, "vertex oops", "place"))
    return Ok

fn onWindow() -> Result[bool, gpu.Problem]:
    g = try gpu.open()
    s = try g.newShader(source, "place", "paint")
    v = try g.newVertices(gpu.encodeFloats([-0.5, -0.5, 0.5, -0.5, 0.0, 0.5]), 8)
    match move window.openScreen():
        case Err(_):
            return Ok(true)
        case Ok(got):
            mut screen = got
            w = screen.open("Triangle", 200, 200)
            t = try g.newSurface(w)
            mut shown = false
            for _ in range(5):
                _ = screen.next(time.millisecond)
                match move t.newFrame(gpu.Color(0.0, 0.0, 0.0, 1.0)):
                    case Some(first):
                        mut f = first
                        f.setData(gpu.encodeFloats([1.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]))
                        f.draw(s, v, 0, 3)
                        f.submit()
                        shown = true
                    case None:
                        pass
            return Ok(shown)

fn aside() -> Result[Void, gpu.Problem]:
    _ = try gpu.open()
    return Ok

impl main(n: int) -> bytes:
    mut out: bytes = []
    if n == 1:
        stayUnseen()
    r = draws(mut out)
    lines(mut out, r)
    other = spawn aside()
    lines(mut out, other.wait())
    match onWindow():
        case Ok(shown):
            out.append("shown" if shown else "not shown")
        case Err(_):
            out.append("failed")
    return out
` + unseen

// A canvas has the triangles that were drawn, a shader that is wrong says why, and
// a window takes several frames.
func TestGraphics(t *testing.T) {
	t.Parallel()
	files := map[string]string{"a.sa": drawing, "spec.sa": "fn main(n: int) -> bytes:\n    ensure true\n"}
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
		t.Skip("std::gpu knows macOS alone")
	}
	exe := filepath.Join(t.TempDir(), "main")
	if err := writeProgram(exe, code); err != nil {
		t.Fatal(err)
	}
	out, err := output(t, exe, showsWindows())
	if strings.HasPrefix(out, "no gpu") {
		t.Skip("this computer has no graphics processor")
	}
	begins := "255 0 0 255 ;0 0 255 255 ;0 0 255 255 ;0 255 0 255 ;255 255 255 255 ;51 0 204 255 ;bad there is no vertex function with this name\nbad "
	if err != nil || !strings.HasPrefix(out, begins) || !strings.Contains(out, "error:") || !strings.HasSuffix(strings.TrimSpace(out), "ok\nnot main\nshown") {
		t.Errorf("got %s, %v", out, err)
	}
}
