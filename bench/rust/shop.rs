mod io;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
struct Fast(u64);
impl Hasher for Fast {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
    fn write(&mut self, _: &[u8]) {}
    fn write_i64(&mut self, n: i64) {
        self.0 = (n as u64).wrapping_mul(0x9E3779B97F4A7C15);
    }
}
type Map = HashMap<i64, u32, BuildHasherDefault<Fast>>;

const LIMIT: i64 = 1000000;

struct Product {
    price: i64,
    supplied: i64,
    sold: i64,
}

struct Item {
    product: u32,
    count: u32,
}

struct Order {
    customer: u32,
    from: u32,
    to: u32,
    refunded: bool,
    total: i64,
}

#[derive(Default)]
struct Shop {
    customers: Map,
    products: Map,
    money: Vec<i64>,
    shelves: Vec<Product>,
    items: Vec<Item>, // of all orders, one after the other
    orders: Vec<Order>,
}

enum Answer {
    Welcome,
    Stocked,
    Sold(i64),
    Refunded(i64),
    Refused(&'static str),
}
use Answer::*;

impl Shop {
    fn order(&mut self, ns: &[i64]) -> Answer {
        let Some(&customer) = self.customers.get(&ns[0]) else { return Refused("unknown customer") };
        let from = self.items.len();
        for pair in ns[1..].chunks_exact(2) {
            let Some(&product) = self.products.get(&pair[0]) else {
                self.items.truncate(from);
                return Refused("unknown product");
            };
            self.items.push(Item { product, count: pair[1] as u32 });
        }
        let new = &self.items[from..];
        let mut total = 0;
        let mut why = None;
        for i in new {
            let p = &self.shelves[i.product as usize];
            let wanted: i64 = new.iter().filter(|k| k.product == i.product).map(|k| k.count as i64).sum();
            if wanted > p.supplied - p.sold {
                why = Some("not enough in stock");
                break;
            }
            total += p.price * i.count as i64;
        }
        let money = &mut self.money[customer as usize];
        if why.is_none() && total > *money {
            why = Some("not enough money");
        }
        if let Some(why) = why {
            self.items.truncate(from);
            return Refused(why);
        }
        *money -= total;
        for i in new {
            self.shelves[i.product as usize].sold += i.count as i64;
        }
        self.orders.push(Order { customer, from: from as u32, to: self.items.len() as u32, refunded: false, total });
        Sold(total)
    }

    fn refund(&mut self, id: i64) -> Answer {
        let Some(o) = self.orders.get_mut(id as usize) else { return Refused("unknown order") };
        if o.refunded {
            return Refused("refunded already");
        }
        o.refunded = true;
        self.money[o.customer as usize] += o.total;
        for i in &self.items[o.from as usize..o.to as usize] {
            self.shelves[i.product as usize].sold -= i.count as i64;
        }
        Refunded(o.total)
    }

    fn perform(&mut self, line: &[u8], ns: &mut Vec<i64>) -> Answer {
        let mut parts = line.split(|&c| c == b',');
        let word = parts.next().unwrap();
        ns.clear();
        for part in parts {
            if part.is_empty() || part.len() > 18 {
                return Refused("unreadable");
            }
            let mut n = 0;
            for &c in part {
                if !c.is_ascii_digit() {
                    return Refused("unreadable");
                }
                n = n * 10 + (c - b'0') as i64;
            }
            if n > LIMIT {
                return Refused("unreadable");
            }
            ns.push(n);
        }
        match (word, ns.len()) {
            (b"order", n) if n >= 3 && n < 1000 && n % 2 == 1 => self.order(ns),
            (b"refund", 1) => self.refund(ns[0]),
            (b"customer", 2) => {
                if self.customers.contains_key(&ns[0]) {
                    return Refused("customer exists");
                }
                if self.money.len() as i64 >= LIMIT {
                    return Refused("too many customers");
                }
                self.customers.insert(ns[0], self.money.len() as u32);
                self.money.push(ns[1]);
                Welcome
            }
            (b"product", 3) => {
                if self.products.contains_key(&ns[0]) {
                    return Refused("product exists");
                }
                self.products.insert(ns[0], self.shelves.len() as u32);
                self.shelves.push(Product { price: ns[1], supplied: ns[2], sold: 0 });
                Stocked
            }
            _ => Refused("unreadable"),
        }
    }
}

fn main() {
    let mut shop = Shop::default();
    let mut ns = Vec::new();
    let mut out = Vec::new();
    for line in io::input().split(|&c| c == b'\n') {
        if line.is_empty() {
            continue;
        }
        match shop.perform(line, &mut ns) {
            Welcome => out.extend_from_slice(b"welcome"),
            Stocked => out.extend_from_slice(b"stocked"),
            Sold(total) => {
                out.extend_from_slice(b"order ");
                io::append(&mut out, shop.orders.len() as i64 - 1);
                out.extend_from_slice(b" costs ");
                io::append(&mut out, total);
            }
            Refunded(total) => {
                out.extend_from_slice(b"refunded ");
                io::append(&mut out, total);
            }
            Refused(why) => {
                out.extend_from_slice(b"refused: ");
                out.extend_from_slice(why.as_bytes());
            }
        }
        out.push(b'\n');
    }
    io::output(&out);
}
