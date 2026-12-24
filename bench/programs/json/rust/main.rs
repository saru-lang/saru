#[path = "../../shared/rust/io.rs"]
mod io;
// Checks and copies in one pass, so it builds no tree.
struct Reader<'a> {
    s: &'a [u8],
    at: usize,
    out: Vec<u8>,
}

impl Reader<'_> {
    fn peek(&self) -> u8 {
        self.s.get(self.at).copied().unwrap_or(0)
    }
    fn spaces(&mut self) {
        while matches!(self.peek(), b' ' | b'\n' | b'\t' | b'\r') {
            self.at += 1;
        }
    }
    fn take(&mut self) {
        self.out.push(self.s[self.at]);
        self.at += 1;
    }
    fn word(&mut self, w: &[u8]) -> bool {
        let ok = self.s[self.at..].starts_with(w);
        if ok {
            self.out.extend_from_slice(w);
            self.at += w.len();
        }
        ok
    }
    fn digits(&mut self) -> bool {
        let from = self.at;
        while self.peek().is_ascii_digit() {
            self.at += 1;
        }
        self.at > from
    }
    fn string(&mut self) -> bool {
        if self.peek() != b'"' {
            return false;
        }
        let from = self.at;
        self.at += 1;
        loop {
            match self.peek() {
                0..=31 => return false,
                b'"' => break,
                b'\\' => {
                    self.at += 1;
                    match self.peek() {
                        b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => self.at += 1,
                        b'u' => {
                            self.at += 1;
                            for _ in 0..4 {
                                if !self.peek().is_ascii_hexdigit() {
                                    return false;
                                }
                                self.at += 1;
                            }
                        }
                        _ => return false,
                    }
                }
                _ => self.at += 1,
            }
        }
        self.at += 1;
        self.out.extend_from_slice(&self.s[from..self.at]);
        true
    }
    fn number(&mut self) -> bool {
        let from = self.at;
        if self.peek() == b'-' {
            self.at += 1;
        }
        if self.peek() == b'0' {
            self.at += 1;
        } else if !self.digits() {
            return false;
        }
        if self.peek() == b'.' {
            self.at += 1;
            if !self.digits() {
                return false;
            }
        }
        if matches!(self.peek(), b'e' | b'E') {
            self.at += 1;
            if matches!(self.peek(), b'+' | b'-') {
                self.at += 1;
            }
            if !self.digits() {
                return false;
            }
        }
        self.out.extend_from_slice(&self.s[from..self.at]);
        true
    }
    fn value(&mut self, depth: u32) -> bool {
        self.spaces();
        let c = self.peek();
        match c {
            b'n' => self.word(b"null"),
            b't' => self.word(b"true"),
            b'f' => self.word(b"false"),
            b'"' => self.string(),
            b'[' | b'{' => {
                if depth == 0 {
                    return false;
                }
                let close = c + 2;
                self.take();
                self.spaces();
                if self.peek() == close {
                    self.take();
                    return true;
                }
                loop {
                    if c == b'{' {
                        self.spaces();
                        if !self.string() {
                            return false;
                        }
                        self.spaces();
                        if self.peek() != b':' {
                            return false;
                        }
                        self.take();
                    }
                    if !self.value(depth - 1) {
                        return false;
                    }
                    self.spaces();
                    let d = self.peek();
                    if d != b',' && d != close {
                        return false;
                    }
                    self.take();
                    if d == close {
                        return true;
                    }
                }
            }
            _ => self.number(),
        }
    }
}

fn main() {
    let s = io::input();
    let mut r = Reader { s, at: 0, out: Vec::with_capacity(s.len() + 16) };
    let mut ok = r.value(1000);
    r.spaces();
    ok &= r.at == s.len();
    if !ok {
        r.out.clear();
        r.out.extend_from_slice(b"not JSON");
    }
    r.out.push(b'\n');
    io::output(&r.out);
}
