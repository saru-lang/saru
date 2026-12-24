#include "../../shared/cpp/io.h"
#include <algorithm>
#include <array>

using Order = std::array<int8_t, 12>;

// The number at the front is kept by itself, and an order whose second turn
// brings 0 to the front needs no copy.
static int64_t turnsOf(const Order &order, Order &xs) {
  int64_t first = order[0], turns = 0;
  if (first == 0) return 0;
  if (order[first] == 0) return 1;
  xs = order;
  for (; first != 0; turns++) {
    int64_t next = xs[first];
    xs[first] = first;
    for (int64_t i = 1, k = first - 1; i < k; i++, k--) std::swap(xs[i], xs[k]);
    first = next;
  }
  return turns;
}

static bool next(Order &order, Order &counts, int64_t n) {
  for (int64_t r = 1; r < n; r++) {
    int8_t first = order[0];
    for (int64_t i = 0; i < r; i++) order[i] = order[i + 1];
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
  Order order{}, counts{}, xs{};
  for (int64_t i = 0; i < n; i++) {
    order[i] = i;
    counts[i] = i + 1;
  }
  int64_t most = 0, sum = 0, k = 0;
  do {
    int64_t turns = turnsOf(order, xs);
    most = std::max(most, turns);
    sum += k++ % 2 == 0 ? turns : -turns;
  } while (next(order, counts, n));
  answer(sum * 1000 + most);
}
