// Compresses files as zlib streams, or reads such files.
use flate2::{Compression, read::ZlibDecoder, write::ZlibEncoder};
use std::io::Write;

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let mut out = std::io::stdout().lock();
    for path in &args[2..] {
        let data = std::fs::read(path)?;
        if args[1] == "deflate" {
            let mut to = ZlibEncoder::new(&mut out, Compression::default());
            to.write_all(&data)?;
            to.finish()?;
        } else {
            std::io::copy(&mut ZlibDecoder::new(&data[..]), &mut out)?;
        }
    }
    out.flush()
}
