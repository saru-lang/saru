#[path = "../../shared/rust/io.rs"]
mod io;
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
    let mut line = vec![0.0; N];
    let mut total = 0;
    for a in left.chunks_exact(N) {
        line.fill(0.0);
        for (&f, r) in a.iter().zip(right.chunks_exact(N)) {
            for (o, &x) in line.iter_mut().zip(r) {
                *o += f * x;
            }
        }
        total += line.iter().map(|&x| small(x)).sum::<i64>();
    }
    let mut out = Vec::new();
    io::append(&mut out, total);
    out.push(b'\n');
    io::output(&out);
}
