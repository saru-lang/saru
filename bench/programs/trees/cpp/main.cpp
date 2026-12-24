#include "../../shared/cpp/io.h"
#include <memory_resource>

// A leaf is no node, as a tree without kids takes no memory in Saru either. The
// nodes of a tree lie in one piece of memory and go together.
struct Node { Node *left, *right; };
using Memory = std::pmr::monotonic_buffer_resource;

static Node *build(Memory &memory, int depth) {
  if (depth == 0) return nullptr;
  Node *left = build(memory, depth - 1), *right = build(memory, depth - 1);
  return new (memory.allocate(sizeof(Node), alignof(Node))) Node{left, right};
}

static int64_t count(const Node *t) { return t ? 1 + count(t->left) + count(t->right) : 1; }

int main(int, char **argv) {
  const int most = number(argv);
  Memory lasting(sizeof(Node) << most);
  const Node *stays = build(lasting, most);
  int64_t total = 0;
  for (int depth = 4; depth <= most; depth += 4) {
    std::vector<std::byte> room(sizeof(Node) << depth);
    for (int64_t i = 0; i < int64_t{1} << (most - depth); i++) {
      Memory memory(room.data(), room.size());
      total += count(build(memory, depth));
    }
  }
  answer(total + count(stays));
}
