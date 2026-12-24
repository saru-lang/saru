#[path = "../../shared/rust/io.rs"]
mod io;

/// A leaf is no node, as a tree without kids takes no memory in Saru either.
struct Node {
    left: Tree,
    right: Tree,
}
type Tree = Option<Box<Node>>;

fn build(depth: i64) -> Tree {
    if depth == 0 {
        return None;
    }
    Some(Box::new(Node { left: build(depth - 1), right: build(depth - 1) }))
}

fn count(t: &Tree) -> i64 {
    t.as_ref().map_or(1, |n| 1 + count(&n.left) + count(&n.right))
}

fn main() {
    let most = io::number();
    let stays = build(most);
    let mut total = 0;
    for depth in (4..=most).step_by(4) {
        for _ in 0..1i64 << (most - depth) {
            total += count(&build(depth));
        }
    }
    println!("{}", total + count(&stays));
}
