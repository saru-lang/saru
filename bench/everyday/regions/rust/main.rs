// Adds up the rows of a table for each region.
use serde::Deserialize;
use std::collections::BTreeMap;

#[derive(Deserialize)]
struct Row {
    region: String,
    bytes: u64,
    ms: u64,
}

#[derive(Default)]
struct Total {
    rows: u64,
    bytes: u64,
    ms: u64,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args().nth(1).ok_or("usage: regions FILE")?;
    let mut table = csv::Reader::from_path(path)?;
    let mut totals: BTreeMap<String, Total> = BTreeMap::new();
    for row in table.deserialize() {
        let row: Row = row?;
        let total = totals.entry(row.region).or_default();
        total.rows += 1;
        total.bytes += row.bytes;
        total.ms += row.ms;
    }
    for (region, total) in &totals {
        println!("{region},{},{},{}", total.rows, total.bytes, total.ms);
    }
    Ok(())
}
