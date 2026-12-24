#[path = "../../shared/rust/io.rs"]
mod io;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
struct Fast(u64);
impl Hasher for Fast {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
    fn write(&mut self, _: &[u8]) {
        unreachable!()
    }
    fn write_i64(&mut self, n: i64) {
        self.0 = (n as u64).wrapping_mul(0x9E3779B97F4A7C15);
    }
}

fn main() {
    let mut m: HashMap<i64, i64, BuildHasherDefault<Fast>> = HashMap::default();
    let (mut x, mut found) = (1, 0);
    for i in 0..io::number() {
        x = io::following(x);
        let key = ((x >> 32) % 0x100000 * 977) as i64;
        match x >> 56 & 7 {
            0..4 => found += m.get(&key).unwrap_or(&0),
            4..7 => _ = m.insert(key, i),
            _ => _ = m.remove(&key),
        }
    }
    println!("{}", found + m.len() as i64);
}
