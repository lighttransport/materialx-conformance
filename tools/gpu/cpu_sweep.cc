// CPU energy sweep of the LightUSD HIP path tracer's reflection BSDF (ptEvaluateReflection),
// compiled from examples/lusdview/raytracer_kernel_src.txt as host C++ (cpu_shim.h). Same
// colour set-up as the path loop. Per-channel hemisphere integral of f cos, midpoint rule in
// (mu = 1 - t^2, phi), binary64 accumulation, half-resolution error estimate.
#include "cpu_shim.h"
#include "kernel_clean.cu"
#include <stdio.h>
#include <vector>
struct Case { const char *name; float base, metal, rough, ior, specW, coatW, coatRough, coatIor, sheenW, sheenRough, mu; };
static void albedo(const Case &c, int n, double out[3]) {
  PtMat m; memset(&m, 0, sizeof m);
  m.base = mk(c.base, c.base, c.base); m.metal = c.metal; m.rough = c.rough; m.ior = c.ior;
  m.specularWeight = c.specW; m.specularColor = mk(1, 1, 1);
  m.coatWeight = c.coatW; m.coatRoughness = c.coatRough; m.coatIor = c.coatIor; m.coatColor = mk(1, 1, 1);
  m.sheenWeight = c.sheenW; m.sheenRoughness = c.sheenRough; m.sheenColor = mk(1, 1, 1);
  F3 nrm = mk(0, 0, 1), v = mk(sqrtf(fmaxf(0.f, 1.f - c.mu * c.mu)), 0.f, c.mu);
  float dr = (m.ior - 1.f) / (m.ior + 1.f), df0 = dr * dr;
  F3 die = scale(m.specularColor, df0 * m.specularWeight);
  F3 f0 = mk(die.x + (m.base.x - die.x) * m.metal, die.y + (m.base.y - die.y) * m.metal, die.z + (m.base.z - die.z) * m.metal);
  F3 dc = scale(m.base, (1.f - m.metal) * (1.f - m.transmission) * (1.f - m.subsurface));
  F3 sc = scale(m.sheenColor, m.sheenWeight * (1.f - m.metal) * (1.f - m.transmission));
  float cr = (m.coatIor - 1.f) / (m.coatIor + 1.f); F3 coatF0 = scale(m.coatColor, cr * cr);
  double s[3] = {0, 0, 0};
  const int NP = 2 * n;
  for (int y = 0; y < n; ++y) {
    double t = (y + .5) / n, mu = 1 - t * t, wmu = 2 * t / n;
    float st = (float)sqrt(fmax(0.0, 1 - mu * mu));
    for (int x = 0; x < NP; ++x) {
      double ph = (x + .5) * 6.283185307179586 / NP;
      F3 l = mk(st * (float)cos(ph), st * (float)sin(ph), (float)mu);
      float pdf; F3 f = ptEvaluateReflection(m, nrm, nrm, v, l, dc, f0, sc, coatF0, m.coatWeight, 1.f, 0.f, 0.f, &pdf);
      double w = mu * wmu * 6.283185307179586 / NP;
      s[0] += f.x * w; s[1] += f.y * w; s[2] += f.z * w;
    }
  }
  out[0] = s[0]; out[1] = s[1]; out[2] = s[2];
}
int main() {
  std::vector<Case> cs;
  const float roughs[] = {0.02f, 0.1f, 0.3f, 0.6f, 1.0f}, mus[] = {0.1f, 0.4f, 0.8f, 1.0f};
  for (float r : roughs) for (float mu : mus) {
    cs.push_back({"white-metal", 1, 1, r, 1.5f, 1, 0, .1f, 1.5f, 0, .5f, mu});
    cs.push_back({"white-dielectric", 1, 0, r, 1.5f, 1, 0, .1f, 1.5f, 0, .5f, mu});
    cs.push_back({"coat-white-dielectric", 1, 0, r, 1.5f, 1, 1, .1f, 1.5f, 0, .5f, mu});
    cs.push_back({"coat-white-metal", 1, 1, r, 1.5f, 1, 1, .1f, 1.5f, 0, .5f, mu});
    cs.push_back({"sheen-white-dielectric", 1, 0, r, 1.5f, 1, 0, .1f, 1.5f, 1, .5f, mu});
    cs.push_back({"black-ior2.4", 0, 0, r, 2.4f, 1, 0, .1f, 1.5f, 0, .5f, mu});
  }
  std::vector<double> a(3 * cs.size()), h(3 * cs.size());
  #pragma omp parallel for schedule(dynamic)
  for (int i = 0; i < (int)cs.size(); ++i) { albedo(cs[i], 1024, &a[3 * i]); albedo(cs[i], 512, &h[3 * i]); }
  for (size_t i = 0; i < cs.size(); ++i) {
    double m = fmax(a[3*i], fmax(a[3*i+1], a[3*i+2])), mh = fmax(h[3*i], fmax(h[3*i+1], h[3*i+2]));
    printf("%-24s rough %.2f mu %.1f albedo %.4f (half %.4f)%s\n", cs[i].name, cs[i].rough, cs[i].mu, m, mh,
           m > 1.005 + fabs(m - mh) ? "  <-- >1" : "");
  }
  return 0;
}
