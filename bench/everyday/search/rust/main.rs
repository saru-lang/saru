// Writes the lines of files that match a regular expression, or only counts them.
use std::io::Write;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let count = args[1] == "count";
    let pattern = regex::bytes::Regex::new(&args[2])?;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for path in &args[3..] {
        let text = std::fs::read(path)?;
        let mut found = 0;
        for line in text.split_inclusive(|&b| b == b'\n') {
            if !pattern.is_match(line.strip_suffix(b"\n").unwrap_or(line)) {
                continue;
            }
            found += 1;
            if !count {
                out.write_all(line)?;
            }
        }
        if count {
            writeln!(out, "{found}")?;
        }
    }
    out.flush()?;
    Ok(())
}
