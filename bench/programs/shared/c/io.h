// What the programs in C share.
#include <fcntl.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/stat.h>

static inline int64_t number(char **argv) { return strtoll(argv[1], NULL, 10); }

static inline void answer(int64_t n) { printf("%" PRId64 "\n", n); }

static inline const uint8_t *input(char **argv, size_t *size) {
  int fd = open(argv[1], O_RDONLY);
  struct stat st;
  if (fd < 0 || fstat(fd, &st) != 0 || st.st_size == 0) exit(2);
  void *p = mmap(NULL, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  if (p == MAP_FAILED) exit(2);
  *size = st.st_size;
  return p;
}
