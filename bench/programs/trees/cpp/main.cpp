#include "../../shared/cpp/io.h"

// A leaf is no node, as a tree without kids takes no memory in Saru either. The
// nodes of a tree lie in one piece of memory and go together. A node tells the
// places of its kids there, counted from 1, and 0 is a leaf.
struct Node { uint32_t left, right; };

struct Nodes {
  std::vector<Node> all;
  uint32_t used = 0;
  explicit Nodes(int depth) : all(size_t{1} << depth) {}

  uint32_t build(int depth) {
    if (depth == 0) return 0;
    uint32_t left = build(depth - 1), right = build(depth - 1);
    all[used] = {left, right};
    return ++used;
  }
  int64_t count(uint32_t at) const {
    return at ? 1 + count(all[at - 1].left) + count(all[at - 1].right) : 1;
  }
};

int main(int, char **argv) {
  const int most = number(argv);
  Nodes lasting(most);
  const uint32_t stays = lasting.build(most);
  int64_t total = 0;
  for (int depth = 4; depth <= most; depth += 4) {
    Nodes nodes(depth);
    for (int64_t i = 0; i < int64_t{1} << (most - depth); i++) {
      nodes.used = 0;
      total += nodes.count(nodes.build(depth));
    }
  }
  answer(total + lasting.count(stays));
}
