// CPU tessellation shared by the CPU and GPU render paths.
// A hair curve is discretised into camera-facing ribbon quads; each vertex
// carries the interpolated BSDF angles so device and host see identical data.
#pragma once

#include <cstdint>
#include <string>
#include <vector>

struct HairMaterial {
  float eta, sigma, vR, vTT, vTRT, s, alpha;
};

struct RibbonVertex {
  float sx, sy;      // screen position (pixels)
  float ti, to;      // longitudinal incidence / exitance
  float go, gt;      // azimuth angles
  float x;           // wrapped azimuth offset
};

struct RibbonQuad {
  RibbonVertex v[4]; // p0-left, p0-right, p1-right, p1-left
  HairMaterial mat;
};

std::vector<RibbonQuad> tessellateRibbons(const std::string &scene,
                                          unsigned seed, int width, int height);

bool writePPM(const std::string &path, int width, int height,
              const std::vector<float> &rgb);
