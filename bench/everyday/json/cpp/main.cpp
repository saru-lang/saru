// Reads a file into values and writes them as JSON again, as often as it is told.
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

#include "types.hpp"

template <typename T>
std::string readAndWrite(const std::string& text) {
    T value = nlohmann::json::parse(text).get<T>();
    return nlohmann::json(value).dump();
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    std::string kind = argv[1];
    std::ifstream file(argv[2], std::ios::binary);
    std::stringstream buffer;
    buffer << file.rdbuf();
    std::string text = buffer.str(), out;
    for (int i = 0; i < std::stoi(argv[3]); i++) {
        if (kind == "twitter") out = readAndWrite<Search>(text);
        else if (kind == "canada") out = readAndWrite<Place>(text);
        else out = readAndWrite<Catalog>(text);
    }
    std::cout << out;
}
