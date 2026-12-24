#[path = "../../shared/rust/io.rs"]
mod io;

fn main() {
    let n = io::number();
    let mut x = 1;
    let mut xs = Vec::with_capacity(n as usize);
    for _ in 0..n {
        x = io::following(x);
        xs.push((x >> 24) as i64);
    }
    xs.sort_unstable();
    let h = xs.iter().fold(0u64, |h, &x| h.wrapping_mul(31).wrapping_add(x as u64));
    println!("{}", h >> 1);
}
