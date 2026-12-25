package main

import (
	"archive/tar"
	"archive/zip"
	"bytes"
	"compress/bzip2"
	"compress/flate"
	"compress/gzip"
	"compress/lzw"
	"image"
	"image/color"
	"image/draw"
	"image/gif"
	"image/jpeg"
	"image/png"
	"io"
	"time"
)

// imageHashCoarse takes the mean colour of one block of 32 by 32, for libraries that
// round in another way.
func imageHashCoarse(h int, img image.Image) int {
	b := img.Bounds()
	w, ht := b.Dx(), b.Dy()
	h = mix(mix(h, w), ht)
	if w == 0 || ht == 0 || w%32 != 0 || ht%32 != 0 {
		return h
	}
	sr, sg, sb := 0, 0, 0
	for dy := range 32 {
		for dx := range 32 {
			r, g, bl, _ := img.At(b.Min.X+w/64*32+dx, b.Min.Y+ht/64*32+dy).RGBA()
			sr += int(r >> 8)
			sg += int(g >> 8)
			sb += int(bl >> 8)
		}
	}
	return mix(mix(mix(h, sr/16384), sg/16384), sb/16384)
}

// imageHashGo takes a few of the pixels.
func imageHashGo(h int, img image.Image) int {
	b := img.Bounds()
	w, ht := b.Dx(), b.Dy()
	h = mix(mix(h, w), ht)
	for i := range 4 * w * ht / 404 {
		r, g, bl, a := img.At(b.Min.X+101*i%w, b.Min.Y+101*i/w).RGBA()
		h = mix(mix(mix(mix(h, int(r>>8)), int(g>>8)), int(bl>>8)), int(a>>8))
	}
	return h
}

func compressBench(which, times int, sec [][]byte) result {
	text := sec[sText]
	switch which {
	case 86, 87, 88:
		level := flate.DefaultCompression
		if which == 86 {
			level = flate.BestSpeed
		} else if which == 88 {
			level = flate.BestCompression
		}
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			w, err := flate.NewWriter(&buf, level)
			if err != nil {
				return -1
			}
			_, _ = w.Write(text)
			_ = w.Close()
			last = buf.Bytes()
			return 0
		})
		r := flate.NewReader(bytes.NewReader(last))
		out, err := io.ReadAll(r)
		must(err)
		h = mixBytes(h, out)
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 89:
		ct := sec[sFlate]
		us, h := benchLoop(times, func(k int) int {
			r := flate.NewReader(bytes.NewReader(ct))
			out, err := io.ReadAll(r)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	case 90:
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			w := gzip.NewWriter(&buf)
			_, _ = w.Write(text)
			_ = w.Close()
			last = buf.Bytes()
			return 0
		})
		r, err := gzip.NewReader(bytes.NewReader(last))
		must(err)
		out, err := io.ReadAll(r)
		must(err)
		h = mixBytes(h, out)
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 91:
		ct := sec[sGzip]
		us, h := benchLoop(times, func(k int) int {
			r, err := gzip.NewReader(bytes.NewReader(ct))
			if err != nil {
				return -1
			}
			out, err := io.ReadAll(r)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	case 92:
		ct := sec[sBzip2]
		us, h := benchLoop(times, func(k int) int {
			r := bzip2.NewReader(bytes.NewReader(ct))
			out, err := io.ReadAll(r)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	case 93:
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			w := lzw.NewWriter(&buf, lzw.LSB, 8)
			_, _ = w.Write(text)
			_ = w.Close()
			last = buf.Bytes()
			return 0
		})
		r := lzw.NewReader(bytes.NewReader(last), lzw.LSB, 8)
		out, err := io.ReadAll(r)
		must(err)
		h = mixBytes(h, out)
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 94:
		ct := sec[sLzw]
		us, h := benchLoop(times, func(k int) int {
			r := lzw.NewReader(bytes.NewReader(ct), lzw.LSB, 8)
			out, err := io.ReadAll(r)
			if err != nil {
				return -1
			}
			return mixBytes(0, out)
		})
		return result{us: us, checksum: h}
	}
	return result{}
}

func archiveBench(which, times int, sec [][]byte) result {
	text := sec[sText]
	switch which {
	case 95:
		ar := sec[sTar]
		us, h := benchLoop(times, func(k int) int {
			r := tar.NewReader(bytes.NewReader(ar))
			hh := 0
			for {
				hd, err := r.Next()
				if err == io.EOF {
					break
				}
				if err != nil {
					return -1
				}
				data, err := io.ReadAll(r)
				if err != nil {
					return -1
				}
				hh = mixBytes(hh, []byte(hd.Name))
				hh = mix(hh, len(data))
				hh = mixBytes(hh, data)
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 96:
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			w := tar.NewWriter(&buf)
			for i := range 16 {
				data := text[i*4096 : (i+1)*4096]
				name := "file" + string(rune('0'+i/10)) + string(rune('0'+i%10)) + ".txt"
				if i < 10 {
					name = "file0" + string(rune('0'+i)) + ".txt"
				}
				_ = w.WriteHeader(&tar.Header{Name: name, Mode: 0o644, Size: int64(len(data)), ModTime: time.Unix(1700000000, 0).UTC(), Format: tar.FormatUSTAR})
				_, _ = w.Write(data)
			}
			_ = w.Close()
			last = buf.Bytes()
			return 0
		})
		r := tar.NewReader(bytes.NewReader(last))
		for {
			hd, err := r.Next()
			if err == io.EOF {
				break
			}
			must(err)
			data, err := io.ReadAll(r)
			must(err)
			h = mixBytes(h, []byte(hd.Name))
			h = mix(h, len(data))
			h = mixBytes(h, data)
		}
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 97:
		ar := sec[sZip]
		us, h := benchLoop(times, func(k int) int {
			r, err := zip.NewReader(bytes.NewReader(ar), int64(len(ar)))
			if err != nil {
				return -1
			}
			hh := 0
			for _, f := range r.File {
				rc, err := f.Open()
				if err != nil {
					return -1
				}
				data, err := io.ReadAll(rc)
				_ = rc.Close()
				if err != nil {
					return -1
				}
				hh = mixBytes(hh, []byte(f.Name))
				hh = mix(hh, len(data))
				hh = mixBytes(hh, data)
			}
			return hh
		})
		return result{us: us, checksum: h}
	case 98:
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			w := zip.NewWriter(&buf)
			for i := range 16 {
				data := text[i*4096 : (i+1)*4096]
				zh := &zip.FileHeader{Name: "file00.txt", Method: zip.Deflate}
				zh.Modified = time.Unix(1700000000, 0).UTC()
				fw, err := w.CreateHeader(zh)
				if err != nil {
					return -1
				}
				_, _ = fw.Write(data)
			}
			_ = w.Close()
			last = buf.Bytes()
			return 0
		})
		r, err := zip.NewReader(bytes.NewReader(last), int64(len(last)))
		must(err)
		for _, f := range r.File {
			rc, err := f.Open()
			must(err)
			data, err := io.ReadAll(rc)
			must(err)
			_ = rc.Close()
			h = mixBytes(h, []byte(f.Name))
			h = mix(h, len(data))
			h = mixBytes(h, data)
		}
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	}
	return result{}
}

func imageBench(which, times int, sec [][]byte) result {
	switch which {
	case 99, 101, 103:
		us, h := benchLoop(times, func(k int) int {
			var img image.Image
			var err error
			if which == 99 {
				img, err = png.Decode(bytes.NewReader(sec[sPNG]))
			} else if which == 101 {
				img, err = jpeg.Decode(bytes.NewReader(sec[sJPEG]))
			} else {
				img, err = gif.Decode(bytes.NewReader(sec[sGIF]))
			}
			if err != nil {
				return -1
			}
			if which == 101 {
				return imageHashCoarse(0, img)
			}
			return imageHashGo(0, img)
		})
		return result{us: us, checksum: h}
	case 100:
		img, err := png.Decode(bytes.NewReader(sec[sPNG]))
		must(err)
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			_ = png.Encode(&buf, img)
			last = buf.Bytes()
			return 0
		})
		dec, err := png.Decode(bytes.NewReader(last))
		must(err)
		h = imageHashGo(h, dec)
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 102:
		img, err := png.Decode(bytes.NewReader(sec[sPNG]))
		must(err)
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			_ = jpeg.Encode(&buf, img, &jpeg.Options{Quality: 80})
			last = buf.Bytes()
			return 0
		})
		dec, err := jpeg.Decode(bytes.NewReader(last))
		must(err)
		h = imageHashCoarse(h, dec)
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 104:
		g, err := gif.DecodeAll(bytes.NewReader(sec[sGIF]))
		must(err)
		var last []byte
		us, h := benchLoop(times, func(k int) int {
			var buf bytes.Buffer
			_ = gif.EncodeAll(&buf, g)
			last = buf.Bytes()
			return 0
		})
		dec, err := gif.DecodeAll(bytes.NewReader(last))
		must(err)
		for _, f := range dec.Image {
			h = imageHashGo(h, f)
		}
		return result{us: us, checksum: h, size: int64(len(last)), hasSize: true}
	case 105:
		base, err := png.Decode(bytes.NewReader(sec[sPNG]))
		must(err)
		rgba, ok := base.(*image.RGBA)
		if !ok {
			rgba = image.NewRGBA(base.Bounds())
			draw.Draw(rgba, base.Bounds(), base, image.Point{}, draw.Src)
		}
		src := image.NewNRGBA(rgba.Bounds())
		for y := range rgba.Bounds().Dy() {
			for x := range rgba.Bounds().Dx() {
				src.SetNRGBA(x, y, color.NRGBA{100, 50, 200, 128})
			}
		}
		us, h := benchLoop(times, func(k int) int {
			dst := image.NewRGBA(rgba.Bounds())
			copy(dst.Pix, rgba.Pix)
			r := image.Rect(16, 16, 16+src.Bounds().Dx(), 16+src.Bounds().Dy()).Intersect(dst.Bounds())
			draw.Draw(dst, r, src, image.Point{}, draw.Over)
			return imageHashCoarse(0, dst)
		})
		return result{us: us, checksum: h}
	}
	return result{}
}
