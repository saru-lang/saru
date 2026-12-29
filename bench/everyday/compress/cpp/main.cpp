// Compresses files as zlib streams, or reads such files.
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

#include <zlib.h>

std::vector<unsigned char> deflated(const std::vector<unsigned char>& data) {
    uLongf size = compressBound(data.size());
    std::vector<unsigned char> out(size);
    // The level whose output is nearest in size to that of the others.
    if (compress2(out.data(), &size, data.data(), data.size(), 3) != Z_OK) throw std::runtime_error("deflate");
    out.resize(size);
    return out;
}

std::vector<unsigned char> inflated(std::vector<unsigned char>& data) {
    z_stream from{};
    if (inflateInit(&from) != Z_OK) throw std::runtime_error("inflate");
    from.next_in = data.data();
    from.avail_in = data.size();
    std::vector<unsigned char> out;
    unsigned char piece[1 << 16];
    int state;
    do {
        from.next_out = piece;
        from.avail_out = sizeof piece;
        state = inflate(&from, Z_NO_FLUSH);
        out.insert(out.end(), piece, from.next_out);
    } while (state == Z_OK);
    inflateEnd(&from);
    if (state != Z_STREAM_END) throw std::runtime_error("inflate");
    return out;
}

int main(int argc, char** argv) {
    for (int i = 2; i < argc; i++) {
        std::ifstream file(argv[i], std::ios::binary);
        std::vector<unsigned char> data((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>());
        auto out = std::string(argv[1]) == "deflate" ? deflated(data) : inflated(data);
        std::cout.write(reinterpret_cast<char*>(out.data()), out.size());
    }
}
