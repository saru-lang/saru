#[path = "../../shared/rust/io.rs"]
mod io;

fn steps(cx: f64, cy: f64) -> i64 {
    let (mut x, mut y) = (0.0, 0.0);
    for i in 0..50 {
        let (xx, yy) = (x * x, y * y);
        if !(xx + yy <= 4.0) {
            return i;
        }
        y = 2.0 * x * y + cy;
        x = xx - yy + cx;
    }
    50
}

fn main() {
    let n = io::number();
    let mut total = 0;
    for row in 0..n {
        let cy = 2.0 * row as f64 / n as f64 - 1.0;
        for column in 0..n {
            total += steps(2.0 * column as f64 / n as f64 - 1.5, cy);
        }
    }
    println!("{total}");
}
