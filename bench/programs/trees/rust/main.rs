#[path = "../../shared/rust/io.rs"]
mod io;

/// A leaf is no node, as a tree without kids takes no memory in Saru either. The
/// nodes of a tree lie in one list and go together, so they name each other by
/// their places in it.
struct Node {
    left: u32,
    right: u32,
}
const LEAF: u32 = u32::MAX;

fn build(nodes: &mut Vec<Node>, depth: i64) -> u32 {
    if depth == 0 {
        return LEAF;
    }
    let (left, right) = (build(nodes, depth - 1), build(nodes, depth - 1));
    nodes.push(Node { left, right });
    nodes.len() as u32 - 1
}

fn count(nodes: &[Node], at: u32) -> i64 {
    if at == LEAF {
        return 1;
    }
    let node = &nodes[at as usize];
    1 + count(nodes, node.left) + count(nodes, node.right)
}

fn main() {
    let most = io::number();
    let mut lasting = Vec::with_capacity(1 << most);
    let stays = build(&mut lasting, most);
    let mut total = 0;
    for depth in (4..=most).step_by(4) {
        let mut nodes = Vec::with_capacity(1 << depth);
        for _ in 0..1i64 << (most - depth) {
            nodes.clear();
            let root = build(&mut nodes, depth);
            total += count(&nodes, root);
        }
    }
    println!("{}", total + count(&lasting, stays));
}
