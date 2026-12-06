#include "ribbon.h"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>

namespace {
constexpr float kPi = 3.14159265358979323846f;

float clampf(float v, float lo, float hi) {
  return std::max(lo, std::min(hi, v));
}

RibbonVertex vertex(float sx, float sy, float width, float height, float tilt,
                    float phi, float eta) {
  RibbonVertex v;
  v.sx = sx;
  v.sy = sy;
  v.ti = tilt;
  v.to = (sy / height - 0.5f) * 1.2f;
  v.go = (sx / width - 0.5f) * 1.8f;
  // Azimuthal refraction sin(go) = eta' sin(gt) with the effective index
  // eta' = sqrt(eta^2 - sin^2 to) / cos to (PBRSpec L2420-2423).
  const float st = std::sin(v.to), ct = std::cos(v.to);
  const float etaP = std::sqrt(eta * eta - st * st) / ct;
  v.gt = std::asin(std::sin(v.go) / etaP);
  v.x = v.go - v.gt + 0.25f * std::cos(phi);
  return v;
}
}

std::vector<RibbonQuad> tessellateRibbons(const std::string &scene,
                                          unsigned seed, int width, int height) {
  std::mt19937 rng(seed);
  std::uniform_real_distribution<float> u(-1.0f, 1.0f);
  const bool helix = scene == "helix";
  const int strands = 48;
  const int segments = 12;
  std::vector<RibbonQuad> quads;
  for (int s = 0; s < strands; ++s) {
    HairMaterial mat;
    mat.eta = 1.35f + 0.55f * (0.5f + 0.5f * u(rng));
    mat.sigma = 0.05f + 0.35f * (0.5f + 0.5f * u(rng));
    mat.vR = 0.006f + 0.02f * (0.5f + 0.5f * u(rng));
    mat.vTT = 0.004f + 0.008f * (0.5f + 0.5f * u(rng));
    mat.vTRT = 0.02f + 0.06f * (0.5f + 0.5f * u(rng));
    mat.s = 0.08f + 0.22f * (0.5f + 0.5f * u(rng));
    mat.alpha = 0.25f * u(rng);
    const float phase = 2.0f * kPi * s / strands + 0.2f * u(rng);
    const float tilt = 0.35f * u(rng);
    const float halfWidth = 1.5f + 1.5f * (0.5f + 0.5f * u(rng));
    for (int seg = 0; seg < segments; ++seg) {
      auto point = [&](float t) {
        const float y = (t - 0.5f) * height * 0.82f;
        float px;
        if (helix) {
          const float a = phase + t * kPi * 1.4f;
          px = width * 0.5f + width * 0.24f * std::cos(a);
        } else {
          px = width * (0.08f + 0.84f * (s + 0.5f) / strands) +
               12.0f * std::sin(t * kPi * 2.0f + phase);
        }
        return std::pair<float, float>(px, height * 0.5f - y);
      };
      const float t0 = static_cast<float>(seg) / segments;
      const float t1 = static_cast<float>(seg + 1) / segments;
      auto p0 = point(t0), p1 = point(t1);
      float dx = p1.first - p0.first, dy = p1.second - p0.second;
      const float len = std::sqrt(dx * dx + dy * dy);
      if (len < 1e-3f) continue;
      const float nx = -dy / len * halfWidth;
      const float ny = dx / len * halfWidth;
      RibbonQuad q;
      q.v[0] = vertex(p0.first - nx, p0.second - ny, width, height, tilt, phase, mat.eta);
      q.v[1] = vertex(p0.first + nx, p0.second + ny, width, height, tilt, phase, mat.eta);
      q.v[2] = vertex(p1.first + nx, p1.second + ny, width, height, tilt, phase, mat.eta);
      q.v[3] = vertex(p1.first - nx, p1.second - ny, width, height, tilt, phase, mat.eta);
      q.mat = mat;
      quads.push_back(q);
    }
  }
  return quads;
}

bool writePPM(const std::string &path, int width, int height,
              const std::vector<float> &rgb) {
  std::ofstream out(path, std::ios::binary);
  if (!out) return false;
  out << "P6\n" << width << ' ' << height << "\n255\n";
  for (size_t i = 0; i < rgb.size(); ++i) {
    const int c = static_cast<int>(clampf(rgb[i], 0.0f, 1.0f) * 255.0f + 0.5f);
    out.put(static_cast<char>(c));
  }
  return out.good();
}
