#include "hair_render.h"

#include "hair_bsdf.h"
#include "ribbon.h"

#include <algorithm>
#include <cmath>
#include <cstdio>

namespace {
struct Bary {
  float a, b, c;
};

bool barycentric(float px, float py, const RibbonVertex &v0,
                 const RibbonVertex &v1, const RibbonVertex &v2, Bary &w) {
  const float d = (v1.sy - v2.sy) * (v0.sx - v2.sx) +
                  (v2.sx - v1.sx) * (v0.sy - v2.sy);
  if (std::abs(d) < 1e-8f) return false;
  w.a = ((v1.sy - v2.sy) * (px - v2.sx) + (v2.sx - v1.sx) * (py - v2.sy)) / d;
  w.b = ((v2.sy - v0.sy) * (px - v2.sx) + (v0.sx - v2.sx) * (py - v2.sy)) / d;
  w.c = 1.0f - w.a - w.b;
  return w.a >= 0.0f && w.b >= 0.0f && w.c >= 0.0f;
}

float lerp(const RibbonVertex &v0, const RibbonVertex &v1,
           const RibbonVertex &v2, const Bary &w, float RibbonVertex::*f) {
  return w.a * (v0.*f) + w.b * (v1.*f) + w.c * (v2.*f);
}
}

bool renderHairCPU(const RenderConfig &cfg, const std::string &out) {
  auto quads = tessellateRibbons(cfg.scene, cfg.seed, cfg.width, cfg.height);
  std::vector<float> rgb(static_cast<size_t>(cfg.width) * cfg.height * 3, 0.02f);
  for (const auto &q : quads) {
    float xmin = cfg.width, xmax = 0, ymin = cfg.height, ymax = 0;
    for (const auto &v : q.v) {
      xmin = std::min(xmin, v.sx); xmax = std::max(xmax, v.sx);
      ymin = std::min(ymin, v.sy); ymax = std::max(ymax, v.sy);
    }
    const int ix0 = std::max(0, static_cast<int>(xmin));
    const int ix1 = std::min(cfg.width - 1, static_cast<int>(xmax) + 1);
    const int iy0 = std::max(0, static_cast<int>(ymin));
    const int iy1 = std::min(cfg.height - 1, static_cast<int>(ymax) + 1);
    for (int y = iy0; y <= iy1; ++y) {
      for (int x = ix0; x <= ix1; ++x) {
        const float px = x + 0.5f, py = y + 0.5f;
        Bary w;
        bool hit = barycentric(px, py, q.v[0], q.v[1], q.v[2], w);
        if (!hit) hit = barycentric(px, py, q.v[0], q.v[2], q.v[3], w);
        if (!hit) continue;
        HairParams p;
        p.eta = q.mat.eta; p.sigma = q.mat.sigma;
        p.vR = q.mat.vR; p.vTT = q.mat.vTT; p.vTRT = q.mat.vTRT;
        p.s = q.mat.s; p.alpha = q.mat.alpha;
        p.ti = lerp(q.v[0], q.v[1], q.v[2], w, &RibbonVertex::ti);
        p.to = lerp(q.v[0], q.v[1], q.v[2], w, &RibbonVertex::to);
        p.go = lerp(q.v[0], q.v[1], q.v[2], w, &RibbonVertex::go);
        p.gt = lerp(q.v[0], q.v[1], q.v[2], w, &RibbonVertex::gt);
        p.x = lerp(q.v[0], q.v[1], q.v[2], w, &RibbonVertex::x);
        const double value = hairResponse(p) * std::cos(p.to);
        const size_t idx = (static_cast<size_t>(y) * cfg.width + x) * 3;
        rgb[idx] += static_cast<float>(value * 0.11);
        rgb[idx + 1] += static_cast<float>(value * 0.08);
        rgb[idx + 2] += static_cast<float>(value * 0.05);
      }
    }
  }
  for (float &c : rgb) c = c / (1.0f + c);
  return writePPM(out, cfg.width, cfg.height, rgb);
}
