// What the programs share: the input is mapped, the output is one write.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <string>
#include <string_view>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <vector>

inline std::string_view input(char **argv) {
  int fd = open(argv[1], O_RDONLY);
  struct stat st;
  if (fd < 0 || fstat(fd, &st) != 0) exit(2);
  if (st.st_size == 0) return {};
  void *p = mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  if (p == MAP_FAILED) exit(2);
  return {static_cast<const char *>(p), static_cast<size_t>(st.st_size)};
}

inline void output(const std::string &s) {
  for (size_t at = 0; at < s.size();) {
    ssize_t n = write(1, s.data() + at, s.size() - at);
    if (n <= 0) exit(2);
    at += n;
  }
}

inline void append(std::string &out, int64_t n) {
  char b[24];
  char *p = b + 24;
  uint64_t u = n < 0 ? 0 - static_cast<uint64_t>(n) : n;
  do *--p = '0' + u % 10; while (u /= 10);
  if (n < 0) *--p = '-';
  out.append(p, b + 24 - p);
}

// For the programs that are given a number and answer with one.
inline int64_t number(char **argv) { return strtoll(argv[1], nullptr, 10); }

inline void answer(int64_t n) {
  std::string out;
  append(out, n);
  out += '\n';
  output(out);
}

// Numbers that follow each other without any order.
inline uint64_t following(uint64_t x) { return x * 6364136223846793005u + 1442695040888963407u; }
