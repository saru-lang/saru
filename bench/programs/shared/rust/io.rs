use std::io::{Read, Write};

extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
}

#[allow(dead_code)]
/// The whole input, mapped rather than read.
pub fn input() -> &'static [u8] {
    use std::os::fd::IntoRawFd;
    let mut f = std::fs::File::open(std::env::args().nth(1).unwrap()).unwrap();
    let n = f.metadata().unwrap().len() as usize;
    if n == 0 {
        let mut v = Vec::new();
        f.read_to_end(&mut v).unwrap();
        return v.leak();
    }
    unsafe {
        let p = mmap(std::ptr::null_mut(), n, 1, 2, f.into_raw_fd(), 0);
        assert!(p as isize != -1);
        std::slice::from_raw_parts(p, n)
    }
}

#[allow(dead_code)]
pub fn output(b: &[u8]) {
    std::io::stdout().lock().write_all(b).unwrap();
}

#[allow(dead_code)]
pub fn append(out: &mut Vec<u8>, n: i64) {
    let mut b = [0u8; 20];
    let mut at = b.len();
    let mut u = n.unsigned_abs();
    loop {
        at -= 1;
        b[at] = b'0' + (u % 10) as u8;
        u /= 10;
        if u == 0 {
            break;
        }
    }
    if n < 0 {
        out.push(b'-');
    }
    out.extend_from_slice(&b[at..]);
}

/// The number that the program is given.
#[allow(dead_code)]
pub fn number() -> i64 {
    std::env::args().nth(1).unwrap().parse().unwrap()
}

/// Numbers that follow each other without any order.
#[allow(dead_code)]
pub fn following(x: u64) -> u64 {
    x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407)
}

/// Gives a bit for each of 64 bytes, the first one lowest. To go through the
/// bits that are set takes one branch for each of them, where asking every byte
/// is guessed wrong at each change.
#[allow(dead_code)]
#[inline(always)]
pub fn bits(is: &[bool; 64]) -> u64 {
    let mut all = 0;
    for (k, part) in is.chunks_exact(8).enumerate() {
        let x = u64::from_le_bytes(std::array::from_fn(|i| part[i] as u8));
        all |= (x.wrapping_mul(0x0102040810204080) >> 56) << (8 * k);
    }
    all
}
