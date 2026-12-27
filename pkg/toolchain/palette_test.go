package toolchain

import (
	"image/color"
	"image/color/palette"
	"math/rand/v2"
	"testing"
)

// The lists are those of Go, and the nearest color is the one that it finds.
func TestPalettes(t *testing.T) {
	t.Parallel()
	r := rand.New(rand.NewPCG(11, 12))
	var data, want []byte
	for _, p := range []color.Palette{palette.WebSafe, palette.Plan9} {
		for _, c := range p {
			r, g, b, a := c.RGBA()
			want = append(want, byte(r>>8), byte(g>>8), byte(b>>8), byte(a>>8))
		}
	}
	for range 2000 {
		c := color.RGBA{uint8(r.Uint32()), uint8(r.Uint32()), uint8(r.Uint32()), 255}
		data = append(data, c.R, c.G, c.B)
		want = append(want, byte(color.Palette(palette.Plan9).Index(c)))
	}
	alike(t, `use std::image::color
use std::image::color::palette

fn add(mut out: bytes, colors: List[color.Color]):
    ensure true
    for i in range(len(colors)):
        out.push(colors[i].red & 255)
        out.push(colors[i].green & 255)
        out.push(colors[i].blue & 255)
        out.push(colors[i].opacity & 255)

impl f(s: bytes) -> bytes:
    mut out: bytes = []
    add(mut out, palette.webSafe())
    colors = palette.plan9()
    add(mut out, colors)
    for i in range(len(s) // 3):
        out.push(palette.nearest(colors, color.rgb(s[3 * i], s[3 * i + 1], s[3 * i + 2])) & 255)
    return out
`, data, want)
}
