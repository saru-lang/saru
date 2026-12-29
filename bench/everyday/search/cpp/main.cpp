// Writes the lines of files that match a regular expression, or only counts them.
#include <fstream>
#include <iostream>
#include <regex>
#include <string>

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    bool count = std::string(argv[1]) == "count";
    std::regex pattern(argv[2], std::regex::optimize);
    for (int i = 3; i < argc; i++) {
        std::ifstream file(argv[i], std::ios::binary);
        if (!file) {
            std::cerr << "cannot read " << argv[i] << "\n";
            return 1;
        }
        size_t found = 0;
        std::string line;
        while (std::getline(file, line)) {
            if (!std::regex_search(line, pattern)) continue;
            found++;
            if (!count) std::cout << line << '\n';
        }
        if (count) std::cout << found << '\n';
    }
}
