#pragma once

#include <string>

bool hairGpuSampleParity(const std::string &csv, double &worstAbs,
                         double &worstRel);

struct RenderConfig {
  int width = 512;
  int height = 512;
  int samples = 16;
  unsigned seed = 12345;
  std::string scene = "curtain";
  std::string backend = "cpu";
};

bool renderHairCPU(const RenderConfig &cfg, const std::string &out);
bool renderHairGPU(const RenderConfig &cfg, const std::string &out,
                   const std::string &backend);
