// Turns a PNG or JPEG file into its pixels, and pixels into such a file.
use image::codecs::{jpeg::JpegEncoder, png::PngEncoder};
use image::{DynamicImage, ImageFormat, RgbaImage};
use std::io::Write;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let data = std::fs::read(&args[2])?;
    let mut out = Vec::new();
    match args[1].as_str() {
        "read-png" => out = image::load_from_memory_with_format(&data, ImageFormat::Png)?.into_rgba8().into_raw(),
        "read-jpeg" => out = image::load_from_memory_with_format(&data, ImageFormat::Jpeg)?.into_rgba8().into_raw(),
        command => {
            let picture = RgbaImage::from_raw(args[3].parse()?, args[4].parse()?, data).ok_or("another size")?;
            if command.ends_with("png") {
                picture.write_with_encoder(PngEncoder::new(&mut out))?;
            } else {
                let picture = DynamicImage::ImageRgba8(picture).into_rgb8();
                picture.write_with_encoder(JpegEncoder::new_with_quality(&mut out, 85))?;
            }
        }
    }
    std::io::stdout().write_all(&out)?;
    Ok(())
}
