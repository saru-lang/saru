#include "../../shared/cpp/io.h"
#include <memory>

// A leaf is no node, as a tree without kids takes no memory in Saru either.
struct Node { std::unique_ptr<Node> left, right; };
using Tree = std::unique_ptr<Node>;

static Tree build(int depth) {
  if (depth == 0) return nullptr;
  return Tree(new Node{build(depth - 1), build(depth - 1)});
}

static int64_t count(const Tree &t) { return t ? 1 + count(t->left) + count(t->right) : 1; }

int main(int, char **argv) {
  const int most = number(argv);
  Tree stays = build(most);
  int64_t total = 0;
  for (int depth = 4; depth <= most; depth += 4)
    for (int64_t i = 0; i < int64_t{1} << (most - depth); i++) total += count(build(depth));
  answer(total + count(stays));
}
