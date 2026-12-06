// Replays the HairSpec golden vectors (tests/hair_renderer/golden.csv) against
// LightRT's native MaterialX hair kernel, common/hair_chiang.hh.
#include "common/hair_chiang.hh"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

int main(int argc, char **argv) {
  if (argc != 2) {
    std::fprintf(stderr, "usage: %s golden.csv\n", argv[0]);
    return 2;
  }
  std::ifstream in(argv[1]);
  std::string line;
  if (!std::getline(in, line)) return 2;
  size_t n = 0;
  double worstAbs = 0.0, worstRel = 0.0;
  while (std::getline(in, line)) {
    if (line.empty()) continue;
    std::vector<double> v;
    std::stringstream ss(line);
    std::string cell;
    while (std::getline(ss, cell, ',')) v.push_back(std::stod(cell));
    if (v.size() != 13) {
      std::fprintf(stderr, "bad row %zu\n", n);
      return 2;
    }
    lightrt_common::hair_chiang::Sample p{v[0], v[1], v[2], v[3], v[4], v[5], v[6],
                                          v[7], v[8], v[9], v[10], v[11]};
    const double got = lightrt_common::hair_chiang::chiangResponse(p);
    const double d = std::fabs(got - v[12]);
    const double r = d / std::max(1.0, std::fabs(v[12]));
    worstAbs = std::max(worstAbs, d);
    worstRel = std::max(worstRel, r);
    if (!std::isfinite(got) || r > 1e-9) {
      std::fprintf(stderr, "case %zu: got %.17g expected %.17g\n", n, got, v[12]);
      return 1;
    }
    ++n;
  }
  std::printf("LightRT hair_chiang replay: %zu cases, worst |err| = %.3e, worst rel = %.3e\n",
              n, worstAbs, worstRel);
  return n > 0 ? 0 : 1;
}
