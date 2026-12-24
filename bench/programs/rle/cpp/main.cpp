#include "../../shared/cpp/io.h"
int main(int, char **argv) {
  std::string_view s = input(argv);
  std::string out;
  for (size_t i = 0; i < s.size();) {
    size_t k = 1;
    while (i + k < s.size() && k < 255 && s[i + k] == s[i]) k++;
    out.push_back(static_cast<char>(k));
    out.push_back(s[i]);
    i += k;
  }
  output(out);
}
