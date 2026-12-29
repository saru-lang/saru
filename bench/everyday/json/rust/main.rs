// Reads a file into values and writes them as JSON again, as often as it is told.
mod types;

use serde::{Serialize, de::DeserializeOwned};
use std::io::Write;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let text = std::fs::read(&args[2])?;
    let times: usize = args[3].parse()?;
    let mut out = Vec::new();
    for _ in 0..times {
        out = match args[1].as_str() {
            "twitter" => read_and_write::<types::Search>(&text)?,
            "canada" => read_and_write::<types::Place>(&text)?,
            _ => read_and_write::<types::Catalog>(&text)?,
        };
    }
    std::io::stdout().write_all(&out)?;
    Ok(())
}

fn read_and_write<T: Serialize + DeserializeOwned>(text: &[u8]) -> serde_json::Result<Vec<u8>> {
    let value: T = serde_json::from_slice(text)?;
    serde_json::to_vec(&value)
}
