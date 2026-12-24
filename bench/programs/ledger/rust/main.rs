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
    fn write(&mut self, _: &[u8]) {}
    fn write_i64(&mut self, n: i64) {
        self.0 = (n as u64).wrapping_mul(0x9E3779B97F4A7C15);
    }
}

struct Account {
    id: i64,
    balance: i64,
}

fn numbers(line: &[u8]) -> Option<([i64; 3], usize)> {
    let mut v = [0; 3];
    let mut n = 0;
    for part in line.split(|&c| c == b',') {
        if n == 3 || part.is_empty() || part.len() > 18 {
            return None;
        }
        for &c in part {
            if !c.is_ascii_digit() {
                return None;
            }
            v[n] = v[n] * 10 + (c - b'0') as i64;
        }
        n += 1;
    }
    Some((v, n))
}

fn main() {
    let mut book: Vec<Account> = Vec::new();
    let mut index: HashMap<i64, u32, BuildHasherDefault<Fast>> = HashMap::default();
    for line in io::input().split(|&c| c == b'\n') {
        match numbers(line) {
            Some(([id, balance, _], 2)) => {
                index.entry(id).or_insert_with(|| {
                    book.push(Account { id, balance });
                    book.len() as u32 - 1
                });
            }
            Some(([from, to, amount], 3)) => {
                let (Some(&a), Some(&b)) = (index.get(&from), index.get(&to)) else { continue };
                let (a, b) = (a as usize, b as usize);
                if a == b || amount <= 0 || amount > book[a].balance || book[b].balance + amount > 1000000000000000000 {
                    continue;
                }
                book[a].balance -= amount;
                book[b].balance += amount;
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    for a in &book {
        io::append(&mut out, a.id);
        out.push(b',');
        io::append(&mut out, a.balance);
        out.push(b'\n');
    }
    io::output(&out);
}
