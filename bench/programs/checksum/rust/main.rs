#[path = "../../shared/rust/io.rs"]
mod io;

/// The second sum counts each byte as often as there are bytes from it to the end
/// of its block, which can be worked out for many bytes at once.
const BLOCK: usize = 128;
const OFTEN: [u8; BLOCK] = {
    let mut n = [0; BLOCK];
    let mut i = 0;
    while i < BLOCK {
        n[i] = (BLOCK - i) as u8;
        i += 1;
    }
    n
};

fn main() {
    let (mut a, mut b) = (1u64, 0u64);
    let (blocks, rest) = io::input().as_chunks::<BLOCK>();
    // The sums of so many blocks fit 32 bits.
    for part in blocks.chunks(32) {
        let (mut sum, mut earlier, mut own) = (0u32, 0u32, 0u32);
        for block in part {
            earlier += sum;
            for i in 0..BLOCK {
                sum += block[i] as u32;
                own += block[i] as u32 * OFTEN[i] as u32;
            }
        }
        b = (b + a * (part.len() * BLOCK) as u64 + earlier as u64 * BLOCK as u64 + own as u64) % 65521;
        a = (a + sum as u64) % 65521;
    }
    for &c in rest {
        a += c as u64;
        b += a;
    }
    let mut out = Vec::new();
    io::append(&mut out, (b % 65521 * 65536 + a % 65521) as i64);
    io::output(&out);
}
