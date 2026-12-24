#include "../../shared/cpp/io.h"
// Checks and copies in one pass, so it builds no tree.
struct Reader {
  const char *p, *end;
  char *out;
  // Pieces are short, and to copy 16 bytes needs no call. There is room behind out.
  void copy(const char *from) {
    size_t n = p - from;
    if (n <= 16 && end - from >= 16) memcpy(out, from, 16);
    else memcpy(out, from, n);
    out += n;
  }
  int at() { return p < end ? static_cast<uint8_t>(*p) : -1; }
  void spaces() { while (p < end && (*p == ' ' || *p == '\n' || *p == '\t' || *p == '\r')) p++; }
  bool digits() { const char *from = p; while (p < end && *p >= '0' && *p <= '9') p++; return p > from; }
  bool word(const char *w, size_t n) {
    if (static_cast<size_t>(end - p) < n || memcmp(p, w, n) != 0) return false;
    memcpy(out, w, n); out += n; p += n;
    return true;
  }
  bool string() {
    if (at() != '"') return false;
    const char *from = p++;
    for (;; p++) {
      if (p >= end || static_cast<uint8_t>(*p) < ' ') return false;
      if (*p == '"') break;
      if (*p != '\\') continue;
      if (++p >= end) return false;
      if (*p == 'u') {
        for (int k = 0; k < 4; k++) { p++; if (p >= end || !isxdigit(static_cast<uint8_t>(*p))) return false; }
      } else if (!memchr("\"\\/bfnrt", *p, 8)) return false;
    }
    p++;
    copy(from);
    return true;
  }
  bool number() {
    const char *from = p;
    if (at() == '-') p++;
    if (at() == '0') p++;
    else if (!digits()) return false;
    if (at() == '.') { p++; if (!digits()) return false; }
    if (at() == 'e' || at() == 'E') {
      p++;
      if (at() == '+' || at() == '-') p++;
      if (!digits()) return false;
    }
    copy(from);
    return true;
  }
  bool value(int depth) {
    spaces();
    switch (at()) {
    case 'n': return word("null", 4);
    case 't': return word("true", 4);
    case 'f': return word("false", 5);
    case '"': return string();
    case '[':
      if (depth == 0) return false;
      *out++ = *p++;
      spaces();
      if (at() == ']') { *out++ = *p++; return true; }
      for (;;) {
        if (!value(depth - 1)) return false;
        spaces();
        int c = at();
        if (c != ',' && c != ']') return false;
        *out++ = *p++;
        if (c == ']') return true;
      }
    case '{':
      if (depth == 0) return false;
      *out++ = *p++;
      spaces();
      if (at() == '}') { *out++ = *p++; return true; }
      for (;;) {
        spaces();
        if (!string()) return false;
        spaces();
        if (at() != ':') return false;
        *out++ = *p++;
        if (!value(depth - 1)) return false;
        spaces();
        int c = at();
        if (c != ',' && c != '}') return false;
        *out++ = *p++;
        if (c == '}') return true;
      }
    default: return number();
    }
  }
};
int main(int, char **argv) {
  std::string_view s = input(argv);
  char *buf = static_cast<char *>(malloc(s.size() + 32));
  Reader r{s.data(), s.data() + s.size(), buf};
  bool ok = r.value(1000);
  if (ok) { r.spaces(); ok = r.p == r.end; }
  if (!ok) { memcpy(buf, "not JSON", 8); r.out = buf + 8; }
  *r.out++ = '\n';
  for (char *p = buf; p < r.out;) {
    ssize_t n = write(1, p, r.out - p);
    if (n <= 0) return 2;
    p += n;
  }
}
