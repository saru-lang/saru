// Adds up the rows of a table for each region.
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>

struct Total {
    long rows = 0, size = 0, ms = 0;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream file(argv[1]);
    std::map<std::string, Total> totals;
    std::string line, id, region, size, ms;
    std::getline(file, line);
    while (std::getline(file, line)) {
        std::istringstream row(line);
        std::getline(row, id, ',');
        std::getline(row, region, ',');
        std::getline(row, size, ',');
        std::getline(row, ms, ',');
        Total& total = totals[region];
        total.rows++;
        total.size += std::stol(size);
        total.ms += std::stol(ms);
    }
    for (const auto& [region, total] : totals)
        std::cout << region << ',' << total.rows << ',' << total.size << ',' << total.ms << '\n';
}
