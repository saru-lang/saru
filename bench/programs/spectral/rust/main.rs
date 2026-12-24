#[path = "../../shared/rust/io.rs"]
mod io;

fn cell(i: usize, j: usize) -> f64 {
    1.0 / ((i + j) * (i + j + 1) / 2 + i + 1) as f64
}

fn multiply(v: &[f64], out: &mut [f64], cell: impl Fn(usize, usize) -> f64) {
    for (i, o) in out.iter_mut().enumerate() {
        *o = v.iter().enumerate().map(|(j, x)| cell(i, j) * x).sum();
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn main() {
    let n = io::number() as usize;
    let (mut u, mut v, mut half) = (vec![1.0; n], vec![0.0; n], vec![0.0; n]);
    for _ in 0..10 {
        multiply(&u, &mut half, cell);
        multiply(&half, &mut v, |i, j| cell(j, i));
        multiply(&v, &mut half, cell);
        multiply(&half, &mut u, |i, j| cell(j, i));
    }
    println!("{}", ((dot(&u, &v) / dot(&v, &v)).sqrt() * 1e9) as i64);
}
