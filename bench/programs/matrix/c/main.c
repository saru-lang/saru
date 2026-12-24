#include "../../shared/c/io.h"
#include <string.h>
enum { N = 1024 };

static int64_t small(double x) {
  int64_t n = (int64_t)x;
  return n > 0 ? n % 65536 : 0;
}

int main(int argc, char **argv) {
  size_t size;
  const uint8_t *s = input(argv, &size);
  if (size != 2 * N * N) return 3;
  double *cells = malloc(size * sizeof *cells);
  for (size_t i = 0; i < size; i++) cells[i] = s[i] * 0.0625;
  const double *left = cells, *right = left + N * N;
  double line[N];
  int64_t total = 0;
  for (size_t i = 0; i < N; i++) {
    memset(line, 0, sizeof line);
    for (size_t k = 0; k < N; k++) {
      double f = left[i * N + k];
      const double *restrict r = right + k * N;
      for (size_t j = 0; j < N; j++) line[j] += f * r[j];
    }
    for (size_t j = 0; j < N; j++) total += small(line[j]);
  }
  answer(total);
}
