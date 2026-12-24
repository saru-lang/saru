// The shop as a server: one thread, kqueue, one write and one sync of the log
// for all requests that came in together.
#include "../../programs/shop/cpp/shop.h"
#include <arpa/inet.h>
#include <cerrno>
#include <ctime>
#include <strings.h>
#include <sys/event.h>
#include <sys/socket.h>

using std::string_view;
struct Request { string_view method, path, body; size_t size; bool keep; };
struct Connection { std::string input, output; size_t sent = 0; bool ends = false; };
struct Part { int fd; size_t from; bool ends; };

static string_view trim(string_view s) {
  while (!s.empty() && (s.back() == ' ' || s.back() == '\t')) s.remove_suffix(1);
  while (!s.empty() && (s.front() == ' ' || s.front() == '\t')) s.remove_prefix(1);
  return s;
}
static bool named(string_view line, string_view name) {
  return line.size() > name.size() && line[name.size()] == ':' && strncasecmp(line.data(), name.data(), name.size()) == 0;
}
static bool number(string_view s, int64_t &n) {
  if (s.empty() || s.size() > 18) return false;
  n = 0;
  for (char c : s) {
    if (c < '0' || c > '9') return false;
    n = n * 10 + (c - '0');
  }
  return true;
}

// Gives 1 for a request, 0 for a part of one and else a negative status.
static int parse(string_view s, Request &r) {
  size_t end = s.substr(0, 16384).find("\r\n\r\n");
  if (end == s.npos) return s.size() < 16384 ? 0 : -431;
  string_view head = s.substr(0, end + 2);
  size_t eol = head.find("\r\n");
  string_view first = head.substr(0, eol);
  size_t a = first.find(' '), b = a == s.npos ? a : first.find(' ', a + 1);
  if (b == s.npos || a == 0 || b == a + 1 || first.find(' ', b + 1) != s.npos) return -400;
  string_view version = first.substr(b + 1);
  if (version != "HTTP/1.1" && version != "HTTP/1.0") return -505;
  int64_t length = 0;
  bool close = version == "HTTP/1.0", coded = false, bad = false;
  int lengths = 0;
  for (head.remove_prefix(eol + 2); !head.empty();) {
    size_t n = head.find('\n');
    if (n == 0 || head[n - 1] != '\r') return -400;
    string_view line = head.substr(0, n - 1);
    head.remove_prefix(n + 1);
    size_t colon = 0;
    while (colon < line.size() && line[colon] > ' ' && line[colon] < 127 && line[colon] != ':') colon++;
    if (colon == 0 || colon == line.size() || line[colon] != ':') return -400;
    string_view value = trim(line.substr(colon + 1));
    if (named(line, "content-length")) {
      if (!number(value, length)) bad = true;
      lengths++;
    } else if (named(line, "transfer-encoding")) {
      coded = true;
    } else if (named(line, "connection")) {
      if (value.size() == 5 && strncasecmp(value.data(), "close", 5) == 0) close = true;
    }
  }
  if (coded) return -501;
  if (bad || lengths > 1) return -400;
  if (length > 1048576) return -413;
  end += 4;
  if (s.size() - end < static_cast<size_t>(length)) return 0;
  r = {first.substr(0, a), first.substr(a + 1, b - a - 1), s.substr(end, length), end + length, !close};
  return 1;
}

static void answer(std::string &out, int status, string_view body, bool keep, bool bare) {
  out += "HTTP/1.1 ";
  append(out, status);
  out += status == 200 ? " OK" : status == 404 ? " Not Found" : status == 409 ? " Conflict" : status == 400 ? " Bad Request" : " Other";
  out += "\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: ";
  append(out, body.size());
  out += keep ? "\r\n\r\n" : "\r\nConnection: close\r\n\r\n";
  if (!bare) out += body;
}

static void low(std::string &out, uint64_t n) { out.append(reinterpret_cast<char *>(&n), 7); }
static uint64_t high(const char *p) {
  uint64_t n = 0;
  memcpy(&n, p, 7);
  return n;
}
static uint64_t checksum(string_view s, uint64_t start) {
  uint64_t sum = start % 2147483647;
  for (unsigned char c : s) sum = (sum * 16807 + c) % 2147483647;
  return sum;
}
static void record(std::string &log, string_view s, uint64_t at) {
  low(log, s.size());
  low(log, at);
  low(log, checksum(s, at));
  log += s;
}

struct Online {
  Shop shop;
  std::string body;
  void look(const Request &r, std::string &out) {
    int64_t id;
    body.clear();
    if (r.path.starts_with("/customer/") && number(r.path.substr(10), id)) {
      if (auto c = shop.customers.find(id); c != shop.customers.end()) append(body, shop.money[c->second]);
    } else if (r.path.starts_with("/product/") && number(r.path.substr(9), id)) {
      if (auto p = shop.products.find(id); p != shop.products.end()) append(body, shop.shelves[p->second].supplied - shop.shelves[p->second].sold);
    }
    int status = body.empty() ? 404 : 200;
    if (body.empty()) body = "not found";
    answer(out, status, body, r.keep, r.method == "HEAD");
  }
  void act(const Request &r, std::string *out) {
    if (r.method != "POST" || r.path != "/") {
      if (out) answer(*out, 404, "not found", r.keep, false);
      return;
    }
    shop.out.clear();
    if (r.body.empty()) shop.refuse("unreadable");
    else shop.line(r.body.data(), r.body.data() + r.body.size());
    shop.out.pop_back();
    if (out) answer(*out, shop.out.starts_with("refused") ? 409 : 200, shop.out, r.keep, false);
  }
};

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  int log_file = open(argv[2], O_RDWR | O_CREAT | O_APPEND | O_CLOEXEC, 0600);
  if (log_file < 0) return 6;
  Online online;
  {
    std::string old;
    struct stat st;
    fstat(log_file, &st);
    old.resize(st.st_size);
    if (read(log_file, old.data(), old.size()) != st.st_size) return 6;
    size_t at = 0;
    while (old.size() - at >= 21) {
      const char *p = old.data() + at;
      uint64_t n = high(p);
      if (n == 0 || old.size() - at - 21 < n) break;
      string_view s(p + 21, n);
      Request r;
      if (checksum(s, high(p + 7)) != high(p + 14) || parse(s, r) != 1) break;
      online.act(r, nullptr);
      at += 21 + n;
    }
    ftruncate(log_file, at);
  }
  int listener = socket(AF_INET, SOCK_STREAM, 0), one = 1;
  setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  sockaddr_in address{};
  address.sin_family = AF_INET;
  address.sin_port = htons(atoi(argv[1]));
  address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (bind(listener, reinterpret_cast<sockaddr *>(&address), sizeof address) != 0 || listen(listener, 1024) != 0) return 6;
  fcntl(listener, F_SETFL, O_NONBLOCK);
  int queue = kqueue();
  auto watch = [&](int fd, int16_t filter, uint16_t flags) {
    struct kevent e;
    EV_SET(&e, fd, filter, flags, 0, 0, nullptr);
    return kevent(queue, &e, 1, nullptr, 0, nullptr) >= 0;
  };
  watch(listener, EVFILT_READ, EV_ADD);
  std::vector<Connection> all;
  std::vector<Part> parts;
  std::string log, out, inbox;
  auto hang_up = [&](int fd) {
    all[fd] = {};
    close(fd);
  };
  struct kevent events[256];
  for (;;) {
    int n = kevent(queue, nullptr, 0, events, 256, nullptr);
    if (n < 0 && errno != EINTR) return 6;
    timespec now;
    clock_gettime(CLOCK_REALTIME, &now);
    uint64_t at = now.tv_sec * 1000 + now.tv_nsec / 1000000;
    parts.clear();
    out.clear();
    for (int i = 0; i < n; i++) {
      int fd = events[i].ident;
      if (fd == listener) {
        for (int c; (c = accept(listener, nullptr, nullptr)) >= 0;) {
          fcntl(c, F_SETFL, O_NONBLOCK);
          setsockopt(c, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one);
          if (all.size() <= static_cast<size_t>(c)) all.resize(c + 1);
          watch(c, EVFILT_READ, EV_ADD);
        }
        continue;
      }
      if (events[i].filter == EVFILT_WRITE) {
        parts.push_back({fd, out.size(), false});
        continue;
      }
      Connection &c = all[fd];
      size_t old = c.input.size();
      if (inbox.size() < old + 65536) inbox.resize(old + 65536);
      memcpy(inbox.data(), c.input.data(), old);
      ssize_t got = read(fd, inbox.data() + old, 65536);
      if (got < 0 && errno == EAGAIN) continue;
      if (got <= 0) {
        hang_up(fd);
        continue;
      }
      string_view s(inbox.data(), old + got);
      size_t from = out.size();
      bool keep = true;
      while (keep && !s.empty()) {
        Request r;
        int k = parse(s, r);
        if (k == 0) break;
        if (k < 0) {
          answer(out, -k, k == -400 ? "Bad Request" : "Other", false, false);
          keep = false;
          break;
        }
        if (r.method == "GET" || r.method == "HEAD") {
          online.look(r, out);
        } else {
          online.act(r, &out);
          record(log, s.substr(0, r.size), at);
        }
        keep = r.keep;
        s.remove_prefix(r.size);
      }
      if (keep) c.input.assign(s);
      parts.push_back({fd, from, !keep});
    }
    if (!log.empty()) {
      for (size_t done = 0; done < log.size();) {
        ssize_t k = write(log_file, log.data() + done, log.size() - done);
        if (k <= 0) return 6;
        done += k;
      }
      if (fcntl(log_file, F_FULLFSYNC) < 0) return 6;
      log.clear();
    }
    for (size_t i = 0; i < parts.size(); i++) {
      auto [fd, from, ends] = parts[i];
      size_t to = i + 1 < parts.size() ? parts[i + 1].from : out.size();
      Connection &c = all[fd];
      c.ends |= ends;
      if (c.output.empty()) {
        ssize_t k = write(fd, out.data() + from, to - from);
        if (k < 0 && errno != EAGAIN) {
          hang_up(fd);
          continue;
        }
        if (k < 0) k = 0;
        c.output.assign(out, from + k, to - from - k);
        c.sent = 0;
      } else {
        c.output.append(out, from, to - from);
        ssize_t k = write(fd, c.output.data() + c.sent, c.output.size() - c.sent);
        if ((k < 0 && errno != EAGAIN) || c.output.size() - c.sent > 67108864) {
          hang_up(fd);
          continue;
        }
        if (k > 0) c.sent += k;
        if (c.sent == c.output.size()) c.output.clear();
      }
      if (!c.output.empty()) watch(fd, EVFILT_WRITE, EV_ADD | EV_ONESHOT);
      else if (c.ends) hang_up(fd);
    }
  }
}
