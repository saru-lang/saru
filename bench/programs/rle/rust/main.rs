#[path = "../../shared/rust/io.rs"]
mod io;

fn write(out: &mut Vec<u8>, c: u8, mut n: usize) {
    while n > 255 {
        out.extend_from_slice(&[255, c]);
        n -= 255;
    }
    out.extend_from_slice(&[n as u8, c]);
}

fn main() {
    let s = io::input();
    if s.is_empty() {
        return;
    }
    let mut out = Vec::with_capacity(2 * s.len());
    let (mut from, mut at) = (0, 1);
    let (parts, _) = s[1..].as_chunks::<64>();
    let (before, _) = s.as_chunks::<64>();
    for (now, before) in parts.iter().zip(before) {
        // Whether another run starts here.
        let mut starts = io::bits(&std::array::from_fn(|k| now[k] != before[k]));
        while starts != 0 {
            let end = at + starts.trailing_zeros() as usize;
            write(&mut out, s[from], end - from);
            from = end;
            starts &= starts - 1;
        }
        at += 64;
    }
    for at in at..s.len() {
        if s[at] != s[at - 1] {
            write(&mut out, s[from], at - from);
            from = at;
        }
    }
    write(&mut out, s[from], s.len() - from);
    io::output(&out);
}
