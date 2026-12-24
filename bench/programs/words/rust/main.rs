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
    fn write(&mut self, b: &[u8]) {
        for c in b.chunks(8) {
            let mut w = [0; 8];
            w[..c.len()].copy_from_slice(c);
            self.0 = (self.0.rotate_left(5) ^ u64::from_le_bytes(w)).wrapping_mul(0x9E3779B97F4A7C15);
        }
    }
    fn write_u8(&mut self, _: u8) {}
    fn write_usize(&mut self, _: usize) {}
}

fn main() {
    let s = io::input();
    let mut at: HashMap<Box<[u8]>, u32, BuildHasherDefault<Fast>> = HashMap::default();
    let mut counts: Vec<i64> = Vec::new();
    let mut word = Vec::new();
    for w in s.split(|c| !c.is_ascii_alphabetic()) {
        if w.is_empty() {
            continue;
        }
        word.clear();
        word.extend(w.iter().map(|c| c | 32));
        if let Some(&i) = at.get(word.as_slice()) {
            counts[i as usize] += 1;
        } else {
            at.insert(word.as_slice().into(), counts.len() as u32);
            counts.push(1);
        }
    }
    let mut keys: Vec<&[u8]> = vec![&[]; counts.len()];
    for (k, &i) in &at {
        keys[i as usize] = k;
    }
    let mut out = Vec::new();
    for (k, &n) in keys.iter().zip(&counts) {
        out.extend_from_slice(k);
        out.push(b' ');
        io::append(&mut out, n);
        out.push(b'\n');
    }
    io::output(&out);
}
