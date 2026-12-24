#include "../../shared/c/io.h"
// The right matrix is laid out in strips of WIDE columns. A strip fits the
// nearest cache, and the sums of ROWS rows for it fit the registers.
enum { N = 1024, ROWS = 4, WIDE = 8 };

static int64_t small(double x) {
  int64_t n = (int64_t)x;
  return n > 0 ? n % 65536 : 0;
}

static int64_t times(const double *left, const double *strip) {
  double sums[ROWS][WIDE] = {{0}};
  for (size_t k = 0; k < N; k++)
    for (size_t r = 0; r < ROWS; r++)
      for (size_t w = 0; w < WIDE; w++) sums[r][w] += left[r * N + k] * strip[k * WIDE + w];
  int64_t total = 0;
  for (size_t r = 0; r < ROWS; r++)
    for (size_t w = 0; w < WIDE; w++) total += small(sums[r][w]);
  return total;
}

int main(int argc, char **argv) {
  size_t size;
  const uint8_t *s = input(argv, &size);
  if (size != 2 * N * N) return 3;
  double *left = malloc(N * N * sizeof *left), *right = malloc(N * N * sizeof *right);
  for (size_t i = 0; i < N * N; i++) left[i] = s[i] * 0.0625;
  for (size_t j = 0; j < N; j += WIDE)
    for (size_t k = 0; k < N; k++)
      for (size_t w = 0; w < WIDE; w++) right[j * N + k * WIDE + w] = s[N * N + k * N + j + w] * 0.0625;
  int64_t total = 0;
  for (size_t j = 0; j < N; j += WIDE)
    for (size_t i = 0; i < N; i += ROWS) total += times(left + i * N, right + j * N);
  answer(total);
}
