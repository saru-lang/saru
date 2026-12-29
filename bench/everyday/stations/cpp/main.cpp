// Writes the least, the mean and the largest measurement of each station.
#include <algorithm>
#include <cstdio>
#include <fstream>
#include <map>
#include <string>
#include <unordered_map>

struct Station {
    double least, most, sum;
    long count;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream file(argv[1]);
    std::unordered_map<std::string, Station> stations;
    std::string name, number;
    while (std::getline(file, name, ';') && std::getline(file, number)) {
        double degrees = std::stod(number);
        auto [at, isNew] = stations.try_emplace(name, Station{degrees, degrees, degrees, 1});
        if (isNew) continue;
        Station& s = at->second;
        s.least = std::min(s.least, degrees);
        s.most = std::max(s.most, degrees);
        s.sum += degrees;
        s.count++;
    }
    std::map<std::string, Station> sorted(stations.begin(), stations.end());
    const char* between = "{";
    for (const auto& [name, s] : sorted) {
        std::printf("%s%s=%.1f/%.1f/%.1f", between, name.c_str(), s.least, s.sum / s.count, s.most);
        between = ", ";
    }
    std::puts("}");
}
