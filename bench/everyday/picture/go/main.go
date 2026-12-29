// Command go turns a PNG or JPEG file into its pixels, and pixels into such a file.
package main

import (
	"bufio"
	"bytes"
	"image"
	"image/draw"
	"image/jpeg"
	"image/png"
	"log"
	"os"
	"strconv"
)

func main() {
	data, err := os.ReadFile(os.Args[2])
	if err != nil {
		log.Fatal(err)
	}
	out := bufio.NewWriter(os.Stdout)
	switch os.Args[1] {
	case "read-png":
		picture, err := png.Decode(bytes.NewReader(data))
		if err != nil {
			log.Fatal(err)
		}
		out.Write(pixels(picture))
	case "read-jpeg":
		picture, err := jpeg.Decode(bytes.NewReader(data))
		if err != nil {
			log.Fatal(err)
		}
		out.Write(pixels(picture))
	case "write-png":
		err = png.Encode(out, from(data))
	case "quick-png":
		err = (&png.Encoder{CompressionLevel: png.BestSpeed}).Encode(out, from(data))
	case "write-jpeg":
		err = jpeg.Encode(out, from(data), &jpeg.Options{Quality: 85})
	}
	if err != nil {
		log.Fatal(err)
	}
	if err := out.Flush(); err != nil {
		log.Fatal(err)
	}
}

func pixels(picture image.Image) []byte {
	if p, ok := picture.(*image.NRGBA); ok {
		return p.Pix
	}
	p := image.NewRGBA(picture.Bounds())
	draw.Draw(p, p.Bounds(), picture, picture.Bounds().Min, draw.Src)
	return p.Pix
}

func from(data []byte) image.Image {
	width, err := strconv.Atoi(os.Args[3])
	if err != nil {
		log.Fatal(err)
	}
	height, err := strconv.Atoi(os.Args[4])
	if err != nil {
		log.Fatal(err)
	}
	return &image.NRGBA{Pix: data, Stride: 4 * width, Rect: image.Rect(0, 0, width, height)}
}
