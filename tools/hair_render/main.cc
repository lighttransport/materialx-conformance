// Standalone hair BSDF verification renderer (CPU reference + GPU kernels).
#include "hair_bsdf.h"
#include "hair_render.h"

#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {
bool readCsv(const std::string &path, std::vector<HairParams> &p,
             std::vector<double> &expected) {
  std::ifstream in(path);
  if (!in) {
    std::fprintf(stderr, "cannot open %s\n", path.c_str());
    return false;
  }
  std::string line;
  std::getline(in, line);  // header
  while (std::getline(in, line)) {
    std::istringstream ss(line);
    double v[13];
    for (int i = 0; i < 13; ++i) {
      std::string cell;
      if (!std::getline(ss, cell, ',') || cell.empty()) return false;
      v[i] = std::strtod(cell.c_str(), nullptr);
    }
    HairParams q{v[0], v[1], v[2], v[3], v[4], v[5], v[6],
                 v[7], v[8], v[9], v[10], v[11]};
    p.push_back(q);
    expected.push_back(v[12]);
  }
  return true;
}

int checkSamples(const std::string &csv) {
  std::vector<HairParams> params;
  std::vector<double> expected;
  if (!readCsv(csv, params, expected)) return 2;
  double worstAbs = 0.0, worstRel = 0.0;
  for (size_t i = 0; i < params.size(); ++i) {
    const double got = hairResponse(params[i]);
    const double d = std::abs(got - expected[i]);
    const double r = d / std::max(1.0, std::abs(expected[i]));
    worstAbs = std::max(worstAbs, d);
    worstRel = std::max(worstRel, r);
    if (!std::isfinite(got) || r > 1e-9) {
      std::fprintf(stderr, "case %zu: got %.17g expected %.17g\n", i, got,
                   expected[i]);
      return 1;
    }
  }
  std::printf("hair renderer CPU parity: %zu cases, worst |err| = %.3e, "
              "worst rel = %.3e\n", params.size(), worstAbs, worstRel);
  return 0;
}
}

int main(int argc, char **argv) {
  std::string csv, out = "hair.ppm", scene = "curtain", backend = "cpu";
  int width = 512, height = 512, samples = 16;
  unsigned seed = 12345;
  bool check = false;
  for (int i = 1; i < argc; ++i) {
    const std::string a = argv[i];
    auto next = [&]() -> std::string {
      if (i + 1 >= argc) {
        std::fprintf(stderr, "missing value for %s\n", a.c_str());
        std::exit(2);
      }
      return argv[++i];
    };
    if (a == "--check") { check = true; csv = next(); }
    else if (a == "--samples-csv") csv = next();
    else if (a == "--width") width = std::atoi(next().c_str());
    else if (a == "--height") height = std::atoi(next().c_str());
    else if (a == "--samples") samples = std::atoi(next().c_str());
    else if (a == "--seed") seed = static_cast<unsigned>(std::strtoul(next().c_str(), nullptr, 10));
    else if (a == "--scene") scene = next();
    else if (a == "--backend") backend = next();
    else if (a == "--out") out = next();
    else {
      std::fprintf(stderr, "unknown option %s\n", a.c_str());
      return 2;
    }
  }
  if (check) return checkSamples(csv);
  RenderConfig cfg;
  cfg.width = width; cfg.height = height; cfg.samples = samples;
  cfg.seed = seed; cfg.scene = scene; cfg.backend = backend;
  const bool ok = (backend == "cuda" || backend == "hip")
                      ? renderHairGPU(cfg, out, backend)
                      : renderHairCPU(cfg, out);
  if (!ok) return 1;
  std::printf("hair render: %s %dx%d samples=%d backend=%s -> %s\n",
              scene.c_str(), width, height, samples, backend.c_str(), out.c_str());
  return 0;
}
