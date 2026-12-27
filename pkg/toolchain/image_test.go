package toolchain

import (
	"bytes"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
)

// raster is a picture as the tests keep it.
type raster struct {
	w, h int
	pix  []byte
}

func (p raster) clone() raster { return raster{p.w, p.h, slices.Clone(p.pix)} }

// onto calls put for each pixel of p that lies on to when p's corner is at x, y.
func (p raster) onto(to raster, x, y int, put func(to, from []byte)) {
	for j := range p.h {
		for i := range p.w {
			if a, b := i+x, j+y; 0 <= a && a < to.w && 0 <= b && b < to.h {
				put(to.pix[(b*to.w+a)*4:][:4], p.pix[(j*p.w+i)*4:][:4])
			}
		}
	}
}

// laid gives what is seen where top lies on below.
func laid(below, top []byte) {
	covers, shows := int(top[3])*255, int(below[3])*(255-int(top[3]))
	all := covers + shows
	if all == 0 {
		clear(below)
		return
	}
	for i := range 3 {
		below[i] = byte((int(top[i])*covers + int(below[i])*shows + all/2) / all)
	}
	below[3] = byte((all + 127) / 255)
}

// Pictures land on each other as they do when it is done pixel by pixel, also
// where they hang over an edge.
func TestPicturesOnPictures(t *testing.T) {
	t.Parallel()
	const w, h, pw, ph = 61, 43, 24, 19
	r := rand.New(rand.NewPCG(5, 6))
	picture := func(w, h int) raster {
		p := raster{w, h, make([]byte, w*h*4)}
		for i := range p.pix {
			p.pix[i] = byte(r.Uint32())
			if i%4 == 3 && r.IntN(3) == 0 {
				p.pix[i] = byte(r.IntN(2) * 255)
			}
		}
		return p
	}
	below, top := picture(w, h), picture(pw, ph)
	red := []byte{200, 10, 60, 190}
	var code strings.Builder
	fmt.Fprintf(&code, `use std::image
use std::image::color
use std::image::draw

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    if len(s) != %d:
        return out
    below = image.Image.fromPixels(%d, %d, s[0:%d].clone())
    top = image.Image.fromPixels(%d, %d, s[%d:%d].clone())
    c = color.Color(200, 10, 60, 190)
`, w*h*4+pw*ph*4, w, h, w*h*4, pw, ph, w*h*4, w*h*4+pw*ph*4)
	var want bytes.Buffer
	n := 0
	try := func(call string, do func(to raster)) {
		n++
		fmt.Fprintf(&code, "    mut p%d = below.clone()\n    draw.%s\n    out.append(p%[1]d.pixels)\n", n, fmt.Sprintf(call, fmt.Sprint("mut p", n)))
		to := below.clone()
		do(to)
		want.Write(to.pix)
	}
	for _, at := range [][2]int{{0, 0}, {10, 7}, {-5, -9}, {50, 30}, {-24, 3}, {61, 43}, {40, -18}} {
		x, y := at[0], at[1]
		put := func(call string, how func(to, from []byte)) {
			try(fmt.Sprintf(call, x, y), func(to raster) { top.onto(to, x, y, how) })
		}
		put("copy(%%s, top, %d, %d)", func(to, from []byte) { copy(to, from) })
		put("drawOver(%%s, top, %d, %d)", laid)
		put("fillThrough(%%s, c, top, %d, %d)", func(to, from []byte) {
			laid(to, []byte{red[0], red[1], red[2], byte((int(red[3])*int(from[3]) + 127) / 255)})
		})
		put(fmt.Sprintf("fill(%%%%s, image.Area(%%d, %%d, %d, %d), c)", pw, ph), func(to, from []byte) { copy(to, red) })
	}
	code.WriteString("    return out\n")
	alike(t, code.String(), append(slices.Clone(below.pix), top.pix...), want.Bytes())
}
