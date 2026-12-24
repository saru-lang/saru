#[path = "../../shared/rust/io.rs"]
mod io;
fn main() {
    let (mut a, mut b) = (1u64, 0u64);
    for part in io::input().chunks(5552) {
        for &c in part {
            a += c as u64;
            b += a;
        }
        a %= 65521;
        b %= 65521;
    }
    let mut out = Vec::new();
    io::append(&mut out, (b * 65536 + a) as i64);
    io::output(&out);
}
