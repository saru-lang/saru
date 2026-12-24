#include "../../shared/c/io.h"

// The number at the front is kept by itself, and an order whose second turn
// brings 0 to the front needs no copy.
static int64_t turns_of(const int8_t *order, int8_t *xs, int64_t n) {
  int64_t first = order[0], turns = 0;
  if (first == 0) return 0;
  if (order[first] == 0) return 1;
  for (int64_t i = 0; i < n; i++) xs[i] = order[i];
  for (; first != 0; turns++) {
    int64_t next = xs[first];
    xs[first] = first;
    for (int64_t i = 1, k = first - 1; i < k; i++, k--) {
      int8_t x = xs[i];
      xs[i] = xs[k];
      xs[k] = x;
    }
    first = next;
  }
  return turns;
}

static int next(int8_t *order, int8_t *counts, int64_t n) {
  for (int64_t r = 1; r < n; r++) {
    int8_t first = order[0];
    for (int64_t i = 0; i < r; i++) order[i] = order[i + 1];
    order[r] = first;
    if (counts[r] > 1) {
      counts[r]--;
      return 1;
    }
    counts[r] = r + 1;
  }
  return 0;
}

int main(int argc, char **argv) {
  int8_t order[12], counts[12], xs[12];
  int64_t n = number(argv), most = 0, sum = 0, k = 0;
  if (n < 3 || n > 12) return 3;
  for (int64_t i = 0; i < n; i++) {
    order[i] = i;
    counts[i] = i + 1;
  }
  do {
    int64_t turns = turns_of(order, xs, n);
    if (turns > most) most = turns;
    sum += k++ % 2 == 0 ? turns : -turns;
  } while (next(order, counts, n));
  answer(sum * 1000 + most);
}
