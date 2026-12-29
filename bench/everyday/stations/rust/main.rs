// Writes the least, the mean and the largest measurement of each station.
use std::collections::HashMap;
use std::io::BufRead;

struct Station {
    least: f64,
    most: f64,
    sum: f64,
    count: u64,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args().nth(1).ok_or("usage: stations FILE")?;
    let mut input = std::io::BufReader::new(std::fs::File::open(path)?);
    let mut stations: HashMap<String, Station> = HashMap::new();
    let mut line = String::new();
    while input.read_line(&mut line)? > 0 {
        let (name, number) = line.trim_end().split_once(';').ok_or("a line without ;")?;
        let degrees: f64 = number.parse()?;
        match stations.get_mut(name) {
            Some(s) => {
                s.least = s.least.min(degrees);
                s.most = s.most.max(degrees);
                s.sum += degrees;
                s.count += 1;
            }
            None => {
                let first = Station { least: degrees, most: degrees, sum: degrees, count: 1 };
                stations.insert(name.to_string(), first);
            }
        }
        line.clear();
    }
    let mut names: Vec<_> = stations.iter().collect();
    names.sort_by_key(|(name, _)| *name);
    let out: Vec<String> = names
        .iter()
        .map(|(name, s)| format!("{name}={:.1}/{:.1}/{:.1}", s.least, s.sum / s.count as f64, s.most))
        .collect();
    println!("{{{}}}", out.join(", "));
    Ok(())
}
