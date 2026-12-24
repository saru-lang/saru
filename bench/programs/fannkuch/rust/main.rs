#[path = "../../shared/rust/io.rs"]
mod io;

type Order = [i8; 12];

/// The number at the front is kept by itself, and an order whose second turn
/// brings 0 to the front needs no copy.
fn turns_of(order: &Order, xs: &mut Order) -> i64 {
    let mut first = order[0] as usize;
    if first == 0 {
        return 0;
    }
    if order[first] == 0 {
        return 1;
    }
    *xs = *order;
    let mut turns = 0;
    while first != 0 {
        let next = xs[first] as usize;
        xs[first] = first as i8;
        let (mut i, mut k) = (1, first - 1);
        while i < k {
            xs.swap(i, k);
            i += 1;
            k -= 1;
        }
        first = next;
        turns += 1;
    }
    turns
}

fn next(order: &mut Order, counts: &mut Order, n: usize) -> bool {
    for r in 1..n {
        let first = order[0];
        for i in 0..r {
            order[i] = order[i + 1];
        }
        order[r] = first;
        if counts[r] > 1 {
            counts[r] -= 1;
            return true;
        }
        counts[r] = r as i8 + 1;
    }
    false
}

fn main() {
    let n = io::number() as usize;
    assert!((3..=12).contains(&n));
    let mut order: Order = std::array::from_fn(|i| i as i8);
    let mut counts: Order = std::array::from_fn(|i| i as i8 + 1);
    let mut xs = [0; 12];
    let (mut most, mut sum, mut k) = (0, 0, 0);
    loop {
        let turns = turns_of(&order, &mut xs);
        most = most.max(turns);
        sum += if k % 2 == 0 { turns } else { -turns };
        k += 1;
        if !next(&mut order, &mut counts, n) {
            break;
        }
    }
    println!("{}", sum * 1000 + most);
}
