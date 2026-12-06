// Export RGB EXR pixels as native float32 for osl_image_compare.py.
// Build: c++ -std=c++17 read_exr_float.cc $(pkg-config --cflags --libs OpenEXR) -o read_exr_float
#include <OpenEXR/ImfChannelList.h>
#include <OpenEXR/ImfFrameBuffer.h>
#include <OpenEXR/ImfInputFile.h>
#include <OpenEXR/ImfHeader.h>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <vector>

int main(int argc, char **argv) {
  if (argc != 2) return 2;
  try {
    Imf::InputFile file(argv[1]);
    const auto window = file.header().dataWindow();
    const int64_t width = int64_t(window.max.x) - window.min.x + 1;
    const int64_t height = int64_t(window.max.y) - window.min.y + 1;
    if (width <= 0 || height <= 0 || width > 16384 || height > 16384 ||
        !file.header().channels().findChannel("R") ||
        !file.header().channels().findChannel("G") ||
        !file.header().channels().findChannel("B")) return 3;
    // FrameBuffer::Slice::Make handles data-window offsets without creating
    // an out-of-bounds pointer for images with nonzero origins.
    std::vector<float> pixels(size_t(width * height * 3));
    Imf::FrameBuffer frame;
    for (int c = 0; c < 3; ++c) {
      const char *names[] = {"R", "G", "B"};
      frame.insert(names[c], Imf::Slice::Make(Imf::FLOAT, pixels.data() + c,
          window, 3 * sizeof(float), size_t(width) * 3 * sizeof(float)));
    }
    file.setFrameBuffer(frame);
    file.readPixels(window.min.y, window.max.y);
    std::printf("%lld %lld\n", static_cast<long long>(width), static_cast<long long>(height));
    return std::fwrite(pixels.data(), sizeof(float), pixels.size(), stdout) == pixels.size() ? 0 : 4;
  } catch (...) {
    return 5;
  }
}
