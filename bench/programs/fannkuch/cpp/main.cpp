#include "../../shared/cpp/io.h"
#include <algorithm>

static int64_t turnsOf(const std::vector<int64_t> &order, std::vector<int64_t> &xs) {
  std::copy(order.begin(), order.end(), xs.begin());
  int64_t turns = 0;
  for (; xs[0] != 0; turns++) std::reverse(xs.begin(), xs.begin() + xs[0] + 1);
  return turns;
}

static bool next(std::vector<int64_t> &order, std::vector<int64_t> &counts) {
  for (size_t r = 1; r < order.size(); r++) {
    int64_t first = order[0];
    for (size_t i = 0; i < r; i++) order[i] = order[i + 1];
    order[r] = first;
    if (counts[r] > 1) {
      counts[r]--;
      return true;
    }
    counts[r] = r + 1;
  }
  return false;
}

int main(int, char **argv) {
  const int64_t n = number(argv);
  if (n < 3 || n > 12) return 3;
  std::vector<int64_t> order(n), counts(n), xs(n);
  for (int64_t i = 0; i < n; i++) {
    order[i] = i;
    counts[i] = i + 1;
  }
  int64_t most = 0, sum = 0, k = 0;
  do {
    int64_t turns = turnsOf(order, xs);
    most = std::max(most, turns);
    sum += k++ % 2 == 0 ? turns : -turns;
  } while (next(order, counts));
  answer(sum * 1000 + most);
}
