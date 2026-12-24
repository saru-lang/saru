#[path = "../../shared/rust/io.rs"]
mod io;
const WIDE: usize = 8;

/// The steps of WIDE points of a row together, those from n on left out.
fn steps(at: i64, n: i64, cy: f64) -> i64 {
    let (mut x, mut y, mut count) = ([0f64; WIDE], [0f64; WIDE], [0; WIDE]);
    let cx: [f64; WIDE] = std::array::from_fn(|k| 2.0 * (at + k as i64) as f64 / n as f64 - 1.5);
    // -1 for a point that is still in.
    let mut inside: [i64; WIDE] = std::array::from_fn(|k| -((at + (k as i64) < n) as i64));
    for _ in 0..50 {
        let mut any = 0;
        for k in 0..WIDE {
            let yy = y[k] * y[k];
            inside[k] &= -((x[k].mul_add(x[k], yy) <= 4.0) as i64);
            count[k] -= inside[k];
            any |= inside[k];
            let next = x[k].mul_add(x[k], -yy) + cx[k];
            y[k] = (2.0 * x[k]).mul_add(y[k], cy);
            x[k] = next;
        }
        if any == 0 {
            break;
        }
    }
    count.iter().sum()
}

fn main() {
    let n = io::number();
    let mut total = 0;
    for row in 0..n {
        let cy = 2.0 * row as f64 / n as f64 - 1.0;
        for at in (0..n).step_by(WIDE) {
            total += steps(at, n, cy);
        }
    }
    println!("{total}");
}
