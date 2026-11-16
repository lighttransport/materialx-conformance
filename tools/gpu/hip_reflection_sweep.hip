// Energy sweep of the LightUSD HIP path tracer's reflection BSDF (ptEvaluateReflection in
// LightUSD examples/lusdview/raytracer_kernel_src.txt, included verbatim), as the path
// loop calls it (f0 / diffuse / sheen / coat colours built the same way). Integrates
// f(v, l) cos(l) over the hemisphere per channel with a midpoint rule in (mu = 1 - t^2, phi),
// binary64 accumulation, one block per case, plus a half-resolution run for the quadrature
// error. Transmission is evaluated inline in the path loop (no BSDF function) and is not
// covered here.
//
// Build: hipcc -O3 -ffp-contract=off -fno-fast-math --offload-arch=gfx1201 \
//          -I<LightUSD>/examples/lusdview -o hip_reflection_sweep hip_reflection_sweep.hip
#include <hip/hip_runtime.h>
#include <math.h>
#include <stdio.h>
#include <vector>

#include "raytracer_kernel_src.txt"

struct Case {
  float base, metal, rough, ior, specW, coatW, coatRough, coatIor, sheenW, sheenRough, mu;
};

__global__ void sweep_kernel(const Case *cases, int n, double *out) {
  const Case c = cases[blockIdx.x];
  PtMat m;
  memset(&m, 0, sizeof m);
  m.base = mk(c.base, c.base, c.base); m.metal = c.metal; m.rough = c.rough; m.ior = c.ior;
  m.specularWeight = c.specW; m.specularColor = mk(1.f, 1.f, 1.f);
  m.coatWeight = c.coatW; m.coatRoughness = c.coatRough; m.coatIor = c.coatIor; m.coatColor = mk(1.f, 1.f, 1.f);
  m.sheenWeight = c.sheenW; m.sheenRoughness = c.sheenRough; m.sheenColor = mk(1.f, 1.f, 1.f);
  F3 nrm = mk(0.f, 0.f, 1.f);
  F3 v = mk(sqrtf(fmaxf(0.f, 1.f - c.mu * c.mu)), 0.f, c.mu);
  // colours exactly as the path loop builds them
  float dielectricR = (m.ior - 1.f) / (m.ior + 1.f), df0 = dielectricR * dielectricR;
  F3 dielectric = scale(m.specularColor, df0 * m.specularWeight);
  F3 f0 = mk(dielectric.x + (m.base.x - dielectric.x) * m.metal, dielectric.y + (m.base.y - dielectric.y) * m.metal,
             dielectric.z + (m.base.z - dielectric.z) * m.metal);
  F3 dc = scale(m.base, (1.f - m.metal) * (1.f - m.transmission) * (1.f - m.subsurface));
  F3 sc = scale(m.sheenColor, m.sheenWeight * (1.f - m.metal) * (1.f - m.transmission));
  float cr = (m.coatIor - 1.f) / (m.coatIor + 1.f);
  F3 coatF0 = scale(m.coatColor, cr * cr);
  double sx[2] = {0, 0}, sy[2] = {0, 0}, sz[2] = {0, 0};
  for (int res = 0; res < 2; ++res) {
    const int NM = res ? n / 2 : n, NP = 2 * NM;
    for (int k = threadIdx.x; k < NM * NP; k += blockDim.x) {
      int y = k / NP, x = k % NP;
      double t = (y + 0.5) / NM, mu = 1.0 - t * t, wmu = 2.0 * t / NM;
      double ph = (x + 0.5) * 6.283185307179586 / NP, wph = 6.283185307179586 / NP;
      float st = (float)sqrt(fmax(0.0, 1.0 - mu * mu));
      F3 l = mk(st * (float)cos(ph), st * (float)sin(ph), (float)mu);
      float pdf;
      F3 f = ptEvaluateReflection(m, nrm, nrm, v, l, dc, f0, sc, coatF0, m.coatWeight, 1.f, 0.f, 0.f, &pdf);
      double w = mu * wmu * wph;
      sx[res] += f.x * w; sy[res] += f.y * w; sz[res] += f.z * w;
    }
  }
  __shared__ double red[6][256];
  for (int r = 0; r < 2; ++r) { red[3 * r][threadIdx.x] = sx[r]; red[3 * r + 1][threadIdx.x] = sy[r]; red[3 * r + 2][threadIdx.x] = sz[r]; }
  __syncthreads();
  for (int s = blockDim.x / 2; s > 0; s >>= 1) {
    if (threadIdx.x < s) for (int q = 0; q < 6; ++q) red[q][threadIdx.x] += red[q][threadIdx.x + s];
    __syncthreads();
  }
  if (threadIdx.x == 0) for (int q = 0; q < 6; ++q) out[blockIdx.x * 6 + q] = red[q][0];
}

int main() {
  struct Named { const char *name; Case c; };
  std::vector<Named> mats;
  const float roughs[] = {0.02f, 0.1f, 0.3f, 0.6f, 1.0f};
  const float mus[] = {0.1f, 0.4f, 0.8f, 1.0f};
  for (float r : roughs) for (float mu : mus) {
    mats.push_back({"white-metal", {1.f, 1.f, r, 1.5f, 1.f, 0.f, .1f, 1.5f, 0.f, .5f, mu}});
    mats.push_back({"white-dielectric", {1.f, 0.f, r, 1.5f, 1.f, 0.f, .1f, 1.5f, 0.f, .5f, mu}});
    mats.push_back({"coat-white-dielectric", {1.f, 0.f, r, 1.5f, 1.f, 1.f, .1f, 1.5f, 0.f, .5f, mu}});
    mats.push_back({"coat-white-metal", {1.f, 1.f, r, 1.5f, 1.f, 1.f, .1f, 1.5f, 0.f, .5f, mu}});
    mats.push_back({"sheen-white-dielectric", {1.f, 0.f, r, 1.5f, 1.f, 0.f, .1f, 1.5f, 1.f, .5f, mu}});
    mats.push_back({"ior2.4-black", {0.f, 0.f, r, 2.4f, 1.f, 0.f, .1f, 1.5f, 0.f, .5f, mu}});
  }
  const int n = (int)mats.size(), N = 1024;
  std::vector<Case> cs(n);
  for (int i = 0; i < n; ++i) cs[i] = mats[i].c;
  Case *dc; double *dout;
  hipMalloc(&dc, sizeof(Case) * n); hipMalloc(&dout, sizeof(double) * 6 * n);
  hipMemcpy(dc, cs.data(), sizeof(Case) * n, hipMemcpyHostToDevice);
  hipLaunchKernelGGL(sweep_kernel, dim3(n), dim3(256), 0, 0, dc, N, dout);
  std::vector<double> out(6 * n);
  if (hipMemcpy(out.data(), dout, sizeof(double) * 6 * n, hipMemcpyDeviceToHost) != hipSuccess) { fprintf(stderr, "HIP failure\n"); return 1; }
  // per material: worst channel albedo over roughness and views
  const char *last = "";
  for (int i = 0; i < n; ++i) {
    double a = fmax(out[6 * i], fmax(out[6 * i + 1], out[6 * i + 2]));
    double h = fmax(out[6 * i + 3], fmax(out[6 * i + 4], out[6 * i + 5]));
    printf("%-24s rough %.2f mu %.1f albedo %.4f (half-res %.4f)%s\n", mats[i].name, mats[i].c.rough, mats[i].c.mu, a, h,
           a > 1.005 + fabs(a - h) ? "  <-- >1" : "");
    (void)last;
  }
  return 0;
}
