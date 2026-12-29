package main

import (
	"bytes"
	"compress/zlib"
	"encoding/json"
	"errors"
	"fmt"
	"image"
	"image/draw"
	_ "image/jpeg"
	_ "image/png"
	"io"
	"math"
	"slices"
	"strconv"
	"strings"
)

var errOther = errors.New("another output")

func equal(ours, other []byte) error {
	if !bytes.Equal(ours, other) {
		return errOther
	}
	return nil
}

// sameLines is for tools that go through a directory in the order in which the system has it.
func sameLines(ours, other []byte) error {
	sorted := func(text []byte) []string { return slices.Sorted(strings.Lines(string(text))) }
	if !slices.Equal(sorted(ours), sorted(other)) {
		return errOther
	}
	return nil
}

// sameWords is for tools that put their numbers in columns.
func sameWords(ours, other []byte) error {
	return equal(bytes.Join(bytes.Fields(ours), nil), bytes.Join(bytes.Fields(other), nil))
}

// sameJSON leaves open in which order members stand, whether one that is null stands there at
// all, and how a float is written, whose last digit may differ: serde_json reads floats faster
// and not exactly, unless a program asks for that.
func sameJSON(ours, other []byte) error {
	read := func(text []byte) (v any, err error) {
		from := json.NewDecoder(bytes.NewReader(text))
		from.UseNumber()
		err = from.Decode(&v)
		return v, err
	}
	a, errA := read(ours)
	b, errB := read(other)
	if err := errors.Join(errA, errB); err != nil {
		return err
	}
	return sameValue(a, b, "")
}

func sameValue(a, b any, path string) error {
	switch a := a.(type) {
	case map[string]any:
		b, ok := b.(map[string]any)
		if !ok {
			break
		}
		for name := range b {
			if _, ok := a[name]; !ok && b[name] != nil {
				return fmt.Errorf("only one has %s.%s", path, name)
			}
		}
		for name, value := range a {
			if err := sameValue(value, b[name], path+"."+name); err != nil {
				return err
			}
		}
		return nil
	case []any:
		b, ok := b.([]any)
		if !ok || len(a) != len(b) {
			break
		}
		for i := range a {
			if err := sameValue(a[i], b[i], fmt.Sprintf("%s[%d]", path, i)); err != nil {
				return err
			}
		}
		return nil
	case json.Number:
		b, ok := b.(json.Number)
		if !ok {
			break
		}
		x, errX := a.Float64()
		y, errY := b.Float64()
		isFloat := strings.ContainsAny(string(a+b), ".eE")
		if a == b || isFloat && errX == nil && errY == nil && math.Abs(x-y) <= 1e-15*math.Abs(x) {
			return nil
		}
	default:
		if a == b {
			return nil
		}
	}
	return fmt.Errorf("%s is %v and %v", path, a, b)
}

// sameInside compares what zlib streams hold.
func sameInside(ours, other []byte) error {
	a, errA := inside(ours)
	b, errB := inside(other)
	if err := errors.Join(errA, errB); err != nil {
		return err
	}
	return equal(a, b)
}

func inside(streams []byte) ([]byte, error) {
	var out bytes.Buffer
	for from := bytes.NewReader(streams); from.Len() > 0; {
		r, err := zlib.NewReader(from)
		if err != nil {
			return nil, err
		}
		if _, err := io.Copy(&out, r); err != nil {
			return nil, err
		}
	}
	return out.Bytes(), nil
}

func samePicture(ours, other []byte) error { return comparePictures(ours, other, equal) }

func nearPicture(ours, other []byte) error { return comparePictures(ours, other, nearPixels) }

func comparePictures(ours, other []byte, same func(a, b []byte) error) error {
	a, errA := decode(ours)
	b, errB := decode(other)
	if err := errors.Join(errA, errB); err != nil {
		return err
	}
	return same(a, b)
}

func decode(file []byte) ([]byte, error) {
	p, _, err := image.Decode(bytes.NewReader(file))
	if err != nil {
		return nil, err
	}
	out := image.NewRGBA(p.Bounds())
	draw.Draw(out, out.Bounds(), p, p.Bounds().Min, draw.Src)
	return out.Pix, nil
}

// near is how far two pictures may be from each other, in the mean of all parts of a color, of
// which the largest is 255. Readers and writers of JPEG round in different ways.
const near = 1.0

func nearPixels(ours, other []byte) error {
	if len(ours) != len(other) {
		return errOther
	}
	sum := 0
	for i := range ours {
		sum += max(int(ours[i])-int(other[i]), int(other[i])-int(ours[i]))
	}
	if far := float64(sum) / float64(len(ours)); far > near {
		return errors.New("the pictures differ by " + strconv.FormatFloat(far, 'f', 2, 64) + " in the mean")
	}
	return nil
}
