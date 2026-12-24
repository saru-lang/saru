#include "../../shared/c/io.h"

static int steps(double cx, double cy) {
  double x = 0, y = 0;
  for (int i = 0; i < 50; i++) {
    double xx = x * x, yy = y * y;
    if (!(xx + yy <= 4.0)) return i;
    y = 2.0 * x * y + cy;
    x = xx - yy + cx;
  }
  return 50;
}

int main(int argc, char **argv) {
  int64_t n = number(argv), total = 0;
  for (int64_t row = 0; row < n; row++) {
    double cy = 2.0 * row / n - 1.0;
    for (int64_t column = 0; column < n; column++) total += steps(2.0 * column / n - 1.5, cy);
  }
  answer(total);
}
