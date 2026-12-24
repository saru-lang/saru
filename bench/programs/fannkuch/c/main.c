#include "../../shared/c/io.h"

static int64_t turns_of(const int64_t *order, int64_t *xs, int64_t n) {
  for (int64_t i = 0; i < n; i++) xs[i] = order[i];
  int64_t turns = 0;
  for (int64_t first; (first = xs[0]) != 0; turns++) {
    for (int64_t i = 0, k = first; i < k; i++, k--) {
      int64_t x = xs[i];
      xs[i] = xs[k];
      xs[k] = x;
    }
  }
  return turns;
}

static int next(int64_t *order, int64_t *counts, int64_t n) {
  for (int64_t r = 1; r < n; r++) {
    int64_t first = order[0];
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
  int64_t n = number(argv), order[12], counts[12], xs[12], most = 0, sum = 0, k = 0;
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
