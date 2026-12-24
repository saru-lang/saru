#[path = "../../shared/rust/io.rs"]
mod io;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

struct Road {
    to: u32,
    length: u32,
}

/// A place and how far it is, in one number, the nearest smallest. To compare two
/// takes no branch that could be guessed wrong.
fn stop(far: u64, place: u32) -> Reverse<u64> {
    Reverse(far << 24 | place as u64)
}

fn main() {
    let n = io::number() as usize;
    let mut x = 1;
    let mut net = Vec::with_capacity(n);
    for _ in 0..n {
        net.push([(); 4].map(|_| {
            x = io::following(x);
            Road { to: ((x >> 32) % n as u64) as u32, length: ((x >> 20) % 1000 + 1) as u32 }
        }));
    }
    let mut far = vec![u64::MAX; n];
    far[0] = 0;
    let mut queue = BinaryHeap::from([stop(0, 0)]);
    while let Some(Reverse(first)) = queue.pop() {
        let (d, place) = (first >> 24, (first & 0xffffff) as usize);
        if d != far[place] {
            continue;
        }
        for road in &net[place] {
            let d = d + road.length as u64;
            let known = &mut far[road.to as usize];
            if d < *known {
                *known = d;
                queue.push(stop(d, road.to));
            }
        }
    }
    println!("{}", far.iter().filter(|&&d| d != u64::MAX).sum::<u64>());
}
