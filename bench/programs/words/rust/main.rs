#[path = "../../shared/rust/io.rs"]
mod io;

struct Entry {
    hash: u64,
    at: u32,
    size: u32,
    count: i64,
}

/// Does for these keys what a HashMap does, in less time.
struct Words {
    keys: Vec<u8>,
    entries: Vec<Entry>,
    /// The high half of a hash and the entry, from 1. Half full at most.
    slots: Vec<(u32, u32)>,
}

fn is_letter(c: u8) -> bool {
    (c | 32).wrapping_sub(b'a') < 26
}

fn mix(h: u64) -> u64 {
    let h = h.wrapping_mul(0x9E3779B97F4A7C15);
    h ^ h >> 32
}

fn hash(word: &[u8]) -> u64 {
    let mut h = word.len() as u64;
    let mut rest = word;
    while rest.len() > 8 {
        let (part, more) = rest.split_first_chunk().unwrap();
        h = mix(h ^ (u64::from_le_bytes(*part) | 0x2020202020202020));
        rest = more;
    }
    mix(h ^ rest.iter().fold(0, |n, &c| n << 8 | (c | 32) as u64))
}

/// Whether a key is a word of the same size and hash. The hashes are the same
/// only if the words are, as long as they have at most 8 letters.
fn same(key: &[u8], word: &[u8]) -> bool {
    word.len() <= 8 || key.iter().zip(word).all(|(k, c)| *k == c | 32)
}

impl Words {
    fn add(&mut self, word: &[u8]) {
        let h = hash(word);
        let tag = (h >> 32) as u32;
        let mask = self.slots.len() - 1;
        let mut at = h as usize & mask;
        loop {
            let (t, k) = self.slots[at];
            if k == 0 {
                break;
            }
            if t == tag {
                let e = &mut self.entries[k as usize - 1];
                if e.hash == h && e.size as usize == word.len() && same(&self.keys[e.at as usize..], word) {
                    e.count += 1;
                    return;
                }
            }
            at = (at + 1) & mask;
        }
        self.entries.push(Entry { hash: h, at: self.keys.len() as u32, size: word.len() as u32, count: 1 });
        self.keys.extend(word.iter().map(|c| c | 32));
        self.slots[at] = (tag, self.entries.len() as u32);
        if self.entries.len() * 2 > self.slots.len() {
            self.grow();
        }
    }

    fn grow(&mut self) {
        let mask = self.slots.len() * 2 - 1;
        self.slots = vec![(0, 0); mask + 1];
        for (k, e) in self.entries.iter().enumerate() {
            let mut at = e.hash as usize & mask;
            while self.slots[at].1 != 0 {
                at = (at + 1) & mask;
            }
            self.slots[at] = ((e.hash >> 32) as u32, k as u32 + 1);
        }
    }
}

fn main() {
    let s = io::input();
    let mut words = Words { keys: Vec::new(), entries: Vec::new(), slots: vec![(0, 0); 4096] };
    let (mut at, mut from) = (0, 0);
    let mut inside = 0; // whether the byte before is a letter
    let (parts, rest) = s.as_chunks::<64>();
    for part in parts {
        let letters = io::bits(&part.map(is_letter));
        let mut edges = letters ^ (letters << 1 | inside);
        inside = letters >> 63;
        while edges != 0 {
            let k = edges.trailing_zeros();
            if letters >> k & 1 == 1 {
                from = at + k as usize;
            } else {
                words.add(&s[from..at + k as usize]);
            }
            edges &= edges - 1;
        }
        at += 64;
    }
    for &c in rest {
        let now = is_letter(c) as u64;
        if now > inside {
            from = at;
        } else if now < inside {
            words.add(&s[from..at]);
        }
        inside = now;
        at += 1;
    }
    if inside == 1 {
        words.add(&s[from..]);
    }
    let mut out = Vec::new();
    for e in &words.entries {
        out.extend_from_slice(&words.keys[e.at as usize..(e.at + e.size) as usize]);
        out.push(b' ');
        io::append(&mut out, e.count);
        out.push(b'\n');
    }
    io::output(&out);
}
