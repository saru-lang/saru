#[path = "../../shared/rust/io.rs"]
mod io;
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering::Relaxed};
use std::thread;
const N: usize = 1024;

fn small(x: f64) -> i64 {
    let n = x as i64;
    if n > 0 { n % 65536 } else { 0 }
}

fn main() {
    let s = io::input();
    assert!(s.len() == 2 * N * N);
    let cells: Vec<f64> = s.iter().map(|&b| b as f64 * 0.0625).collect();
    let (left, right) = cells.split_at(N * N);
    let (next, total) = (AtomicUsize::new(0), AtomicI64::new(0));
    let work = || {
        let mut line = vec![0.0; N];
        let mut sum = 0;
        loop {
            let first = next.fetch_add(4, Relaxed);
            if first >= N {
                break;
            }
            for a in left[first * N..(first + 4) * N].chunks_exact(N) {
                line.fill(0.0);
                for (&f, r) in a.iter().zip(right.chunks_exact(N)) {
                    for (o, &x) in line.iter_mut().zip(r) {
                        *o += f * x;
                    }
                }
                sum += line.iter().map(|&x| small(x)).sum::<i64>();
            }
        }
        total.fetch_add(sum, Relaxed);
    };
    thread::scope(|s| {
        for _ in 1..thread::available_parallelism().unwrap().get() {
            s.spawn(&work);
        }
        work();
    });
    let mut out = Vec::new();
    io::append(&mut out, total.into_inner());
    out.push(b'\n');
    io::output(&out);
}
