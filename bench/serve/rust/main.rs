// The shop as a server: one thread, kqueue, one write and one sync of the log
// for all requests that came in together.
#[allow(dead_code)]
#[path = "../../programs/shared/rust/io.rs"]
mod io;
#[path = "../../programs/shop/rust/market.rs"]
mod market;
use std::io::{ErrorKind, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::{AsRawFd, RawFd};

#[repr(C)]
#[derive(Clone, Copy)]
struct Event {
    ident: usize,
    filter: i16,
    flags: u16,
    fflags: u32,
    data: isize,
    udata: usize,
}
extern "C" {
    fn kqueue() -> i32;
    fn kevent(q: i32, changes: *const Event, n: i32, events: *mut Event, room: i32, wait: *const u8) -> i32;
}
const READ: i16 = -1;
const WRITE: i16 = -2;

fn watch(q: i32, fd: RawFd, filter: i16, flags: u16) {
    let e = Event {
        ident: fd as usize,
        filter,
        flags,
        fflags: 0,
        data: 0,
        udata: 0,
    };
    unsafe { kevent(q, &e, 1, std::ptr::null_mut(), 0, std::ptr::null()) };
}

struct Request<'a> {
    method: &'a [u8],
    path: &'a [u8],
    body: &'a [u8],
    size: usize,
    keep: bool,
}
enum Parsed<'a> {
    Got(Request<'a>),
    More,
    Bad(i64),
}
use Parsed::*;

struct Connection {
    stream: TcpStream,
    input: Vec<u8>,
    output: Vec<u8>,
    sent: usize,
    ends: bool,
}
struct Part {
    fd: usize,
    from: usize,
    ends: bool,
}

fn find(s: &[u8], c: u8) -> Option<usize> {
    s.iter().position(|&x| x == c)
}
fn trim(mut s: &[u8]) -> &[u8] {
    while let [rest @ .., b' ' | b'\t'] = s {
        s = rest;
    }
    while let [b' ' | b'\t', rest @ ..] = s {
        s = rest;
    }
    s
}
fn number(s: &[u8]) -> Option<i64> {
    if s.is_empty() || s.len() > 18 {
        return None;
    }
    s.iter().try_fold(0, |n, &c| c.is_ascii_digit().then(|| n * 10 + (c - b'0') as i64))
}

fn parse(s: &[u8]) -> Parsed<'_> {
    let part = &s[..s.len().min(16384)];
    let Some(end) = part.windows(4).position(|w| w == b"\r\n\r\n") else {
        return if s.len() < 16384 { More } else { Bad(431) };
    };
    let mut head = &s[..end + 2];
    let eol = head.windows(2).position(|w| w == b"\r\n").unwrap();
    let mut first = head[..eol].split(|&c| c == b' ');
    let (Some(method), Some(path), Some(version), None) = (first.next(), first.next(), first.next(), first.next()) else {
        return Bad(400);
    };
    if method.is_empty() || path.is_empty() {
        return Bad(400);
    }
    if version != b"HTTP/1.1" && version != b"HTTP/1.0" {
        return Bad(505);
    }
    let (mut length, mut lengths, mut coded, mut bad, mut close) = (0, 0, false, false, version == b"HTTP/1.0");
    head = &head[eol + 2..];
    while !head.is_empty() {
        let n = find(head, b'\n').unwrap();
        if n == 0 || head[n - 1] != b'\r' {
            return Bad(400);
        }
        let line = &head[..n - 1];
        head = &head[n + 1..];
        let Some(colon) = line.iter().position(|&c| !(c > b' ' && c < 127 && c != b':')) else {
            return Bad(400);
        };
        if colon == 0 || line[colon] != b':' {
            return Bad(400);
        }
        let (name, value) = (&line[..colon], trim(&line[colon + 1..]));
        if name.eq_ignore_ascii_case(b"content-length") {
            lengths += 1;
            match number(value) {
                Some(n) => length = n,
                None => bad = true,
            }
        } else if name.eq_ignore_ascii_case(b"transfer-encoding") {
            coded = true;
        } else if name.eq_ignore_ascii_case(b"connection") && value.eq_ignore_ascii_case(b"close") {
            close = true;
        }
    }
    if coded {
        return Bad(501);
    }
    if bad || lengths > 1 {
        return Bad(400);
    }
    if length > 1048576 {
        return Bad(413);
    }
    let size = end + 4 + length as usize;
    if s.len() < size {
        return More;
    }
    Got(Request {
        method,
        path,
        body: &s[end + 4..size],
        size,
        keep: !close,
    })
}

fn answer(out: &mut Vec<u8>, status: i64, body: &[u8], keep: bool, bare: bool) {
    out.extend_from_slice(b"HTTP/1.1 ");
    io::append(out, status);
    out.extend_from_slice(match status {
        200 => b" OK",
        400 => b" Bad Request",
        404 => b" Not Found",
        409 => b" Conflict",
        _ => b" Other",
    });
    out.extend_from_slice(b"\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: ");
    io::append(out, body.len() as i64);
    out.extend_from_slice(if keep { b"\r\n\r\n" } else { b"\r\nConnection: close\r\n\r\n" });
    if !bare {
        out.extend_from_slice(body);
    }
}

fn high(s: &[u8]) -> u64 {
    let mut b = [0; 8];
    b[..7].copy_from_slice(&s[..7]);
    u64::from_le_bytes(b)
}
fn checksum(s: &[u8], start: u64) -> u64 {
    s.iter().fold(start % 2147483647, |sum, &c| (sum * 16807 + c as u64) % 2147483647)
}
fn record(log: &mut Vec<u8>, s: &[u8], at: u64) {
    for n in [s.len() as u64, at, checksum(s, at)] {
        log.extend_from_slice(&n.to_le_bytes()[..7]);
    }
    log.extend_from_slice(s);
}

#[derive(Default)]
struct Online {
    shop: market::Shop,
    ns: Vec<i64>,
    body: Vec<u8>,
}

impl Online {
    fn look(&mut self, r: &Request, out: &mut Vec<u8>) {
        self.body.clear();
        if let Some(id) = r.path.strip_prefix(b"/customer/").and_then(number) {
            if let Some(&c) = self.shop.customers.get(&id) {
                io::append(&mut self.body, self.shop.money[c as usize]);
            }
        } else if let Some(id) = r.path.strip_prefix(b"/product/").and_then(number) {
            if let Some(&p) = self.shop.products.get(&id) {
                let p = &self.shop.shelves[p as usize];
                io::append(&mut self.body, p.supplied - p.sold);
            }
        }
        let bare = r.method == b"HEAD";
        if self.body.is_empty() {
            answer(out, 404, b"not found", r.keep, bare);
        } else {
            answer(out, 200, &self.body, r.keep, bare);
        }
    }

    fn act(&mut self, r: &Request, out: &mut Vec<u8>) {
        if r.method != b"POST" || r.path != b"/" {
            return answer(out, 404, b"not found", r.keep, false);
        }
        self.body.clear();
        let refused = self.shop.answer(r.body, &mut self.ns, &mut self.body);
        answer(out, if refused { 409 } else { 200 }, &self.body, r.keep, false);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .append(true)
        .create(true)
        .open(&args[2])
        .unwrap();
    let mut online = Online::default();
    let mut out = Vec::new();
    {
        let mut old = Vec::new();
        file.read_to_end(&mut old).unwrap();
        let mut at = 0;
        while old.len() - at >= 21 {
            let p = &old[at..];
            let n = high(p) as usize;
            if n == 0 || p.len() - 21 < n {
                break;
            }
            let s = &p[21..21 + n];
            if checksum(s, high(&p[7..])) != high(&p[14..]) {
                break;
            }
            let Got(r) = parse(s) else { break };
            online.act(&r, &mut out);
            out.clear();
            at += 21 + n;
        }
        file.set_len(at as u64).unwrap();
    }
    let listener = TcpListener::bind(("127.0.0.1", args[1].parse().unwrap())).unwrap();
    listener.set_nonblocking(true).unwrap();
    let q = unsafe { kqueue() };
    watch(q, listener.as_raw_fd(), READ, 1);
    let mut all: Vec<Option<Connection>> = Vec::new();
    let mut parts: Vec<Part> = Vec::new();
    let mut log = Vec::new();
    let mut inbox: Vec<u8> = Vec::new();
    let mut events = [Event {
        ident: 0,
        filter: 0,
        flags: 0,
        fflags: 0,
        data: 0,
        udata: 0,
    }; 256];
    loop {
        let n = unsafe { kevent(q, std::ptr::null(), 0, events.as_mut_ptr(), 256, std::ptr::null()) };
        let at = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_millis() as u64;
        parts.clear();
        out.clear();
        for e in &events[..n.max(0) as usize] {
            let fd = e.ident;
            if fd == listener.as_raw_fd() as usize {
                while let Ok((stream, _)) = listener.accept() {
                    stream.set_nonblocking(true).unwrap();
                    let c = stream.as_raw_fd();
                    if all.len() <= c as usize {
                        all.resize_with(c as usize + 1, || None);
                    }
                    all[c as usize] = Some(Connection {
                        stream,
                        input: Vec::new(),
                        output: Vec::new(),
                        sent: 0,
                        ends: false,
                    });
                    watch(q, c, READ, 1);
                }
                continue;
            }
            if e.filter == WRITE {
                parts.push(Part {
                    fd,
                    from: out.len(),
                    ends: false,
                });
                continue;
            }
            let Some(c) = &mut all[fd] else { continue };
            let old = c.input.len();
            if inbox.len() < old + 65536 {
                inbox.resize(old + 65536, 0);
            }
            inbox[..old].copy_from_slice(&c.input);
            let got = match c.stream.read(&mut inbox[old..old + 65536]) {
                Ok(n) if n > 0 => n,
                Err(e) if e.kind() == ErrorKind::WouldBlock => continue,
                _ => {
                    all[fd] = None;
                    continue;
                }
            };
            let mut s = &inbox[..old + got];
            let from = out.len();
            let mut keep = true;
            while keep && !s.is_empty() {
                match parse(s) {
                    More => break,
                    Bad(status) => {
                        answer(
                            &mut out,
                            status,
                            if status == 400 { b"Bad Request" } else { b"Other" },
                            false,
                            false,
                        );
                        keep = false;
                    }
                    Got(r) => {
                        if r.method == b"GET" || r.method == b"HEAD" {
                            online.look(&r, &mut out);
                        } else {
                            online.act(&r, &mut out);
                            record(&mut log, &s[..r.size], at);
                        }
                        keep = r.keep;
                        s = &s[r.size..];
                    }
                }
            }
            c.input.clear();
            if keep {
                c.input.extend_from_slice(s);
            }
            parts.push(Part { fd, from, ends: !keep });
        }
        if !log.is_empty() {
            file.write_all(&log).unwrap();
            file.sync_all().unwrap(); // F_FULLFSYNC on macOS
            log.clear();
        }
        for i in 0..parts.len() {
            let Part { fd, from, ends } = parts[i];
            let to = parts.get(i + 1).map_or(out.len(), |p| p.from);
            let Some(c) = &mut all[fd] else { continue };
            c.ends |= ends;
            let fresh = c.output.is_empty();
            if !fresh {
                c.output.extend_from_slice(&out[from..to]);
            }
            let sent = match c.stream.write(if fresh { &out[from..to] } else { &c.output[c.sent..] }) {
                Ok(n) => n,
                Err(e) if e.kind() == ErrorKind::WouldBlock => 0,
                Err(_) => {
                    all[fd] = None;
                    continue;
                }
            };
            if fresh {
                c.output.extend_from_slice(&out[from + sent..to]);
                c.sent = 0;
            } else {
                c.sent += sent;
                if c.sent == c.output.len() {
                    c.output.clear();
                }
            }
            if c.output.len() - c.sent.min(c.output.len()) > 67108864 {
                all[fd] = None;
            } else if !c.output.is_empty() {
                watch(q, fd as i32, WRITE, 0x11);
            } else if c.ends {
                all[fd] = None;
            }
        }
    }
}
