#[path = "../../shared/rust/io.rs"]
mod io;
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering::Relaxed};
use std::thread;

/// The right matrix is laid out in strips of WIDE columns. A strip fits the
/// nearest cache, and the sums of ROWS rows for it fit the registers.
const N: usize = 1024;
const ROWS: usize = 4;
const WIDE: usize = 8;

fn small(x: f64) -> i64 {
    let n = x as i64;
    if n > 0 { n % 65536 } else { 0 }
}

fn times(left: &[f64], strip: &[f64]) -> i64 {
    let (rows, _) = left.as_chunks::<N>();
    let rows: &[[f64; N]; ROWS] = rows.try_into().unwrap();
    let strip: &[[f64; WIDE]; N] = strip.as_chunks().0.try_into().unwrap();
    let mut sums = [[0.0; WIDE]; ROWS];
    for k in 0..N {
        for r in 0..ROWS {
            for w in 0..WIDE {
                sums[r][w] = rows[r][k].mul_add(strip[k][w], sums[r][w]);
            }
        }
    }
    sums.iter().flatten().map(|&x| small(x)).sum()
}

/// The two matrices, the right one in strips.
fn scaled(s: &[u8]) -> (Vec<f64>, Vec<f64>) {
    assert!(s.len() == 2 * N * N);
    let (left, right) = s.split_at(N * N);
    let mut strips = Vec::with_capacity(N * N);
    for j in (0..N).step_by(WIDE) {
        for row in right.chunks_exact(N) {
            strips.extend(row[j..j + WIDE].iter().map(|&b| b as f64 * 0.0625));
        }
    }
    (left.iter().map(|&b| b as f64 * 0.0625).collect(), strips)
}

fn main() {
    let (left, right) = scaled(io::input());
    let (next, total) = (AtomicUsize::new(0), AtomicI64::new(0));
    let work = || {
        let mut sum = 0;
        while let Some(strip) = right.chunks_exact(N * WIDE).nth(next.fetch_add(1, Relaxed)) {
            sum += left.chunks_exact(N * ROWS).map(|rows| times(rows, strip)).sum::<i64>();
        }
        total.fetch_add(sum, Relaxed);
    };
    thread::scope(|s| {
        for _ in 1..thread::available_parallelism().unwrap().get() {
            s.spawn(&work);
        }
        work();
    });
    println!("{}", total.into_inner());
}
