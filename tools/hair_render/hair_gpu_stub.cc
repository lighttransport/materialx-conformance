// CPU-only stub: GPU render path is compiled in hair_gpu.cu.
#include "hair_render.h"
#include <cstdio>

bool renderHairGPU(const RenderConfig &cfg, const std::string &out,
                   const std::string &backend) {
  std::fprintf(stderr, "hair_render: GPU backend '%s' not compiled in this "
              "binary; using CPU reference\n", backend.c_str());
  return renderHairCPU(cfg, out);
}
