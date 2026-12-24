#include "../../shared/cpp/io.h"
constexpr int WIDE = 8;

// The steps of WIDE points of a row together, those from n on left out.
static int64_t steps(int64_t at, int64_t n, double cy) {
  double cx[WIDE], x[WIDE] = {}, y[WIDE] = {};
  int64_t in[WIDE], count[WIDE] = {}, total = 0; // in is -1 for a point that is still in
  for (int k = 0; k < WIDE; k++) {
    cx[k] = 2.0 * (at + k) / n - 1.5;
    in[k] = -(at + k < n);
  }
  for (int i = 0; i < 50; i++) {
    int64_t any = 0;
    for (int k = 0; k < WIDE; k++) {
      double xx = x[k] * x[k], yy = y[k] * y[k];
      in[k] &= -static_cast<int64_t>(xx + yy <= 4.0);
      count[k] -= in[k];
      any |= in[k];
      y[k] = 2.0 * x[k] * y[k] + cy;
      x[k] = xx - yy + cx[k];
    }
    if (!any) break;
  }
  for (int k = 0; k < WIDE; k++) total += count[k];
  return total;
}

int main(int, char **argv) {
  int64_t n = number(argv), total = 0;
  for (int64_t row = 0; row < n; row++)
    for (int64_t at = 0; at < n; at += WIDE) total += steps(at, n, 2.0 * row / n - 1.0);
  answer(total);
}
