#[path = "../../shared/rust/io.rs"]
mod io;

fn turns_of(order: &[usize], xs: &mut [usize]) -> i64 {
    xs.copy_from_slice(order);
    let mut turns = 0;
    while xs[0] != 0 {
        let first = xs[0];
        xs[..=first].reverse();
        turns += 1;
    }
    turns
}

fn next(order: &mut [usize], counts: &mut [usize]) -> bool {
    for r in 1..order.len() {
        let first = order[0];
        for i in 0..r {
            order[i] = order[i + 1];
        }
        order[r] = first;
        if counts[r] > 1 {
            counts[r] -= 1;
            return true;
        }
        counts[r] = r + 1;
    }
    false
}

fn main() {
    let n = io::number() as usize;
    assert!((3..=12).contains(&n));
    let mut order: Vec<usize> = (0..n).collect();
    let mut counts: Vec<usize> = (1..=n).collect();
    let mut xs = vec![0; n];
    let (mut most, mut sum, mut k) = (0, 0, 0);
    loop {
        let turns = turns_of(&order, &mut xs);
        most = most.max(turns);
        sum += if k % 2 == 0 { turns } else { -turns };
        k += 1;
        if !next(&mut order, &mut counts) {
            break;
        }
    }
    println!("{}", sum * 1000 + most);
}
