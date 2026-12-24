#[path = "../../shared/rust/io.rs"]
mod io;
fn main() {
    let s = io::input();
    let mut out = Vec::new();
    let mut i = 0;
    while i < s.len() {
        let rest = &s[i..s.len().min(i + 255)];
        let k = rest.iter().position(|&c| c != s[i]).unwrap_or(rest.len());
        out.extend_from_slice(&[k as u8, s[i]]);
        i += k;
    }
    io::output(&out);
}
