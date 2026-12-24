#[path = "../../shared/rust/io.rs"]
mod io;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

struct Road {
    to: usize,
    length: i64,
}

fn main() {
    let n = io::number() as usize;
    let mut x = 1;
    let mut net = Vec::new();
    for _ in 0..n * 4 {
        x = io::following(x);
        net.push(Road { to: (x >> 32) as usize % n, length: ((x >> 20) % 1000 + 1) as i64 });
    }
    let mut far = vec![i64::MAX; n];
    far[0] = 0;
    let mut queue = BinaryHeap::from([Reverse((0, 0))]);
    while let Some(Reverse((d, place))) = queue.pop() {
        if d != far[place] {
            continue;
        }
        for road in &net[place * 4..place * 4 + 4] {
            let d = d + road.length;
            if d < far[road.to] {
                far[road.to] = d;
                queue.push(Reverse((d, road.to)));
            }
        }
    }
    println!("{}", far.iter().filter(|&&d| d != i64::MAX).sum::<i64>());
}
