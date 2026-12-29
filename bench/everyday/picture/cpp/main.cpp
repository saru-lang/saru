// Turns a PNG or JPEG file into its pixels, and pixels into such a file.
#include <cstdio>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

#include <jpeglib.h>
#include <png.h>

using Bytes = std::vector<unsigned char>;

Bytes readPng(const Bytes& data) {
    png_image picture{};
    picture.version = PNG_IMAGE_VERSION;
    if (!png_image_begin_read_from_memory(&picture, data.data(), data.size())) throw std::runtime_error(picture.message);
    picture.format = PNG_FORMAT_RGBA;
    Bytes pixels(PNG_IMAGE_SIZE(picture));
    if (!png_image_finish_read(&picture, nullptr, pixels.data(), 0, nullptr)) throw std::runtime_error(picture.message);
    return pixels;
}

Bytes writePng(const Bytes& pixels, unsigned width, unsigned height) {
    png_image picture{};
    picture.version = PNG_IMAGE_VERSION;
    picture.width = width;
    picture.height = height;
    picture.format = PNG_FORMAT_RGBA;
    png_alloc_size_t size = PNG_IMAGE_PNG_SIZE_MAX(picture);
    Bytes out(size);
    if (!png_image_write_to_memory(&picture, out.data(), &size, 0, pixels.data(), 0, nullptr)) throw std::runtime_error(picture.message);
    out.resize(size);
    return out;
}

Bytes readJpeg(const Bytes& data) {
    jpeg_decompress_struct from;
    jpeg_error_mgr errors;
    from.err = jpeg_std_error(&errors);
    jpeg_create_decompress(&from);
    jpeg_mem_src(&from, data.data(), data.size());
    jpeg_read_header(&from, TRUE);
    from.out_color_space = JCS_EXT_RGBA;
    jpeg_start_decompress(&from);
    size_t row = from.output_width * 4;
    Bytes pixels(row * from.output_height);
    while (from.output_scanline < from.output_height) {
        unsigned char* at = pixels.data() + row * from.output_scanline;
        jpeg_read_scanlines(&from, &at, 1);
    }
    jpeg_finish_decompress(&from);
    jpeg_destroy_decompress(&from);
    return pixels;
}

Bytes writeJpeg(Bytes& pixels, unsigned width, unsigned height) {
    jpeg_compress_struct to;
    jpeg_error_mgr errors;
    to.err = jpeg_std_error(&errors);
    jpeg_create_compress(&to);
    unsigned char* data = nullptr;
    unsigned long size = 0;
    jpeg_mem_dest(&to, &data, &size);
    to.image_width = width;
    to.image_height = height;
    to.input_components = 4;
    to.in_color_space = JCS_EXT_RGBA;
    jpeg_set_defaults(&to);
    jpeg_set_quality(&to, 85, TRUE);
    jpeg_start_compress(&to, TRUE);
    while (to.next_scanline < height) {
        unsigned char* at = pixels.data() + size_t(width) * 4 * to.next_scanline;
        jpeg_write_scanlines(&to, &at, 1);
    }
    jpeg_finish_compress(&to);
    jpeg_destroy_compress(&to);
    Bytes out(data, data + size);
    free(data);
    return out;
}

int main(int argc, char** argv) {
    std::string command = argv[1];
    std::ifstream file(argv[2], std::ios::binary);
    Bytes data((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>()), out;
    if (command == "read-png") out = readPng(data);
    else if (command == "read-jpeg") out = readJpeg(data);
    else if (command == "write-png") out = writePng(data, std::stoul(argv[3]), std::stoul(argv[4]));
    else out = writeJpeg(data, std::stoul(argv[3]), std::stoul(argv[4]));
    std::cout.write(reinterpret_cast<char*>(out.data()), out.size());
}
