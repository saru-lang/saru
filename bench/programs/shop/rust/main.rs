#[path = "../../shared/rust/io.rs"]
mod io;
mod market;

fn main() {
    let mut shop = market::Shop::default();
    let mut ns = Vec::new();
    let mut out = Vec::new();
    for line in io::input().split(|&c| c == b'\n') {
        if !line.is_empty() {
            shop.answer(line, &mut ns, &mut out);
            out.push(b'\n');
        }
    }
    io::output(&out);
}
