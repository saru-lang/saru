#[path = "../../shared/rust/io.rs"]
mod io;

/// Adds column j of the matrix, or row j if it is turned. That the loop over the
/// rows is the inner one lets several be worked out at once, and each still adds
/// in the same order.
fn multiply<const TURNED: bool>(v: &[f64], out: &mut [f64]) {
    out.fill(0.0);
    for (j, x) in (0u32..).zip(v) {
        for (i, o) in (0u32..).zip(out.iter_mut()) {
            let cell = 1.0 / ((i + j) * (i + j + 1) / 2 + if TURNED { j } else { i } + 1) as f64;
            *o = cell.mul_add(*x, *o);
        }
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn main() {
    let n = io::number() as usize;
    let (mut u, mut v, mut half) = (vec![1.0; n], vec![0.0; n], vec![0.0; n]);
    for _ in 0..10 {
        multiply::<false>(&u, &mut half);
        multiply::<true>(&half, &mut v);
        multiply::<false>(&v, &mut half);
        multiply::<true>(&half, &mut u);
    }
    println!("{}", ((dot(&u, &v) / dot(&v, &v)).sqrt() * 1e9) as i64);
}
