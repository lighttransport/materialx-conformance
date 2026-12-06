// Standalone hair BSDF device kernel, compiled by both nvcc and hipcc.
// CPU tessellation is uploaded verbatim; the device evaluates the same BSDF
// denotation as hair_bsdf.cc and compares against the golden vectors.
#if defined(__HIP__)
#include <hip/hip_runtime.h>
#define cudaMalloc hipMalloc
#define cudaFree hipFree
#define cudaMemcpy hipMemcpy
#define cudaMemcpyHostToDevice hipMemcpyHostToDevice
#define cudaMemcpyDeviceToHost hipMemcpyDeviceToHost
#else
#include <cuda_runtime.h>
#endif

#include "hair_bsdf.h"
#include "hair_render.h"
#include "ribbon.h"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#define HD __host__ __device__

namespace {
constexpr double kPiD = 3.14159265358979323846;

HD double i0dev(double z) {
  const double a = z * z / 4.0;
  double term = 1.0, acc = 1.0;
  for (int k = 0; k < 400; ++k) {
    term *= a / static_cast<double>((k + 1) * (k + 1));
    acc += term;
  }
  return acc;
}

HD double fresnelDev(double eta, double c) {
  if (eta * eta + c * c < 1.0) return 1.0;
  const double g = sqrt(eta * eta + c * c - 1.0);
  const double r = (g - c) / (g + c);
  const double q = (c * (g + c) - 1.0) / (c * (g - c) + 1.0);
  return 0.5 * r * r * (1.0 + q * q);
}

HD double mpDev(double v, double si, double ci, double so, double co) {
  return exp(-(si * so) / v) * i0dev(ci * co / v) /
         (2.0 * v * sinh(1.0 / v));
}

HD double responseDev(const HairParams &p) {
  const double co = cos(p.go), cot = cos(p.gt);
  const double so = sin(p.to), cto = cos(p.to);
  const double thetaT = so / p.eta;  // sin(theta_t), PBRSpec L2457
  const double ctt = sqrt(1.0 - thetaT * thetaT);
  const double f = fresnelDev(p.eta, cto * co);
  const double t = exp(-p.sigma * (2.0 * cot / ctt));
  const double oneF = 1.0 - f;
  const double aR = f;
  const double aTT = oneF * oneF * t;
  const double aTRT = oneF * oneF * f * t * t;
  const double aTRRTP = oneF * oneF * f * f * t * t * t / (1.0 - f * t);
  const double vs[4] = {p.vR, p.vTT, p.vTRT, p.vTRT};
  const double sh[4] = {p.ti + 2.0 * p.alpha, p.ti - p.alpha,
                        p.ti - 4.0 * p.alpha, p.ti};
  double m[4];
  for (int i = 0; i < 4; ++i)
    m[i] = mpDev(vs[i], sin(sh[i]), cos(sh[i]), so, cto);
  const double sp = p.s * sqrt(kPiD / 8.0);
  const double e = exp(-p.x / sp);
  const double n = e / (sp * (1.0 + e) * (1.0 + e)) /
                   (1.0 / (1.0 + exp(-kPiD / sp)) -
                    1.0 / (1.0 + exp(kPiD / sp)));
  return aR * m[0] * n + aTT * m[1] * n + aTRT * m[2] * n +
         aTRRTP * m[3] / (2.0 * kPiD);
}

HD bool baryDev(float px, float py, const RibbonVertex &a,
               const RibbonVertex &b, const RibbonVertex &c, float &wa,
               float &wb, float &wc) {
  const float d = (b.sy - c.sy) * (a.sx - c.sx) + (c.sx - b.sx) * (a.sy - c.sy);
  if (fabsf(d) < 1e-8f) return false;
  wa = ((b.sy - c.sy) * (px - c.sx) + (c.sx - b.sx) * (py - c.sy)) / d;
  wb = ((c.sy - a.sy) * (px - c.sx) + (a.sx - c.sx) * (py - c.sy)) / d;
  wc = 1.0f - wa - wb;
  return wa >= 0.0f && wb >= 0.0f && wc >= 0.0f;
}

HD float mix3(const RibbonVertex &a, const RibbonVertex &b,
              const RibbonVertex &c, float wa, float wb, float wc,
              float RibbonVertex::*f) {
  return wa * (a.*f) + wb * (b.*f) + wc * (c.*f);
}

extern "C" __global__ void hairRenderKernel(const RibbonQuad *quads, int nq,
                                            int w, int h, float *out) {
  const int x = blockIdx.x * blockDim.x + threadIdx.x;
  const int y = blockIdx.y * blockDim.y + threadIdx.y;
  if (x >= w || y >= h) return;
  const float px = x + 0.5f, py = y + 0.5f;
  float acc[3] = {0.02f, 0.02f, 0.02f};
  for (int i = 0; i < nq; ++i) {
    const RibbonQuad &q = quads[i];
    float xmin = w, xmax = 0, ymin = h, ymax = 0;
#pragma unroll
    for (int k = 0; k < 4; ++k) {
      xmin = fminf(xmin, q.v[k].sx); xmax = fmaxf(xmax, q.v[k].sx);
      ymin = fminf(ymin, q.v[k].sy); ymax = fmaxf(ymax, q.v[k].sy);
    }
    if (px < xmin || px > xmax || py < ymin || py > ymax) continue;
    float wa, wb, wc;
    if (!baryDev(px, py, q.v[0], q.v[1], q.v[2], wa, wb, wc) &&
        !baryDev(px, py, q.v[0], q.v[2], q.v[3], wa, wb, wc))
      continue;
    HairParams p;
    p.eta = q.mat.eta; p.sigma = q.mat.sigma;
    p.vR = q.mat.vR; p.vTT = q.mat.vTT; p.vTRT = q.mat.vTRT;
    p.s = q.mat.s; p.alpha = q.mat.alpha;
    p.ti = mix3(q.v[0], q.v[1], q.v[2], wa, wb, wc, &RibbonVertex::ti);
    p.to = mix3(q.v[0], q.v[1], q.v[2], wa, wb, wc, &RibbonVertex::to);
    p.go = mix3(q.v[0], q.v[1], q.v[2], wa, wb, wc, &RibbonVertex::go);
    p.gt = mix3(q.v[0], q.v[1], q.v[2], wa, wb, wc, &RibbonVertex::gt);
    p.x = mix3(q.v[0], q.v[1], q.v[2], wa, wb, wc, &RibbonVertex::x);
    const double value = responseDev(p) * cos(p.to);
    acc[0] += (float)(value * 0.11);
    acc[1] += (float)(value * 0.08);
    acc[2] += (float)(value * 0.05);
  }
  const int idx = (y * w + x) * 3;
  out[idx] = acc[0] / (1.0f + acc[0]);
  out[idx + 1] = acc[1] / (1.0f + acc[1]);
  out[idx + 2] = acc[2] / (1.0f + acc[2]);
}

extern "C" __global__ void hairResponseKernel(const HairParams *in,
                                              double *out, int n) {
  int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) out[i] = responseDev(in[i]);
}
}  // namespace

bool hairGpuSampleParity(const std::string &csv, double &worstAbs,
                         double &worstRel) {
  std::ifstream in(csv);
  std::string line;
  if (!in) return false;
  std::getline(in, line);
  std::vector<HairParams> hp;
  std::vector<double> expected;
  while (std::getline(in, line)) {
    std::istringstream ss(line);
    double v[13];
    for (int i = 0; i < 13; ++i) {
      std::string cell;
      if (!std::getline(ss, cell, ',') || cell.empty()) return false;
      v[i] = strtod(cell.c_str(), nullptr);
    }
    HairParams p{v[0], v[1], v[2], v[3], v[4], v[5], v[6],
                 v[7], v[8], v[9], v[10], v[11]};
    hp.push_back(p);
    expected.push_back(v[12]);
  }
  const int n = static_cast<int>(hp.size());
  HairParams *dIn = nullptr;
  double *dOut = nullptr;
  if (cudaMalloc(&dIn, hp.size() * sizeof(HairParams)) != 0) {
    std::fprintf(stderr, "hair GPU: cudaMalloc(dIn) failed\n");
    return false;
  }
  if (cudaMalloc(&dOut, hp.size() * sizeof(double)) != 0) {
    std::fprintf(stderr, "hair GPU: cudaMalloc(dOut) failed\n");
    return false;
  }
  (void)cudaMemcpy(dIn, hp.data(), hp.size() * sizeof(HairParams),
             cudaMemcpyHostToDevice);
  hairResponseKernel<<<(n + 63) / 64, 64>>>(dIn, dOut, n);
  std::vector<double> got(n);
  (void)cudaMemcpy(got.data(), dOut, n * sizeof(double), cudaMemcpyDeviceToHost);
  (void)cudaFree(dIn);
  (void)cudaFree(dOut);
  worstAbs = worstRel = 0.0;
  for (int i = 0; i < n; ++i) {
    const double d = std::abs(got[i] - expected[i]);
    worstAbs = std::max(worstAbs, d);
    worstRel = std::max(worstRel, d / std::max(1.0, std::abs(expected[i])));
    if (!std::isfinite(got[i]) ||
        d / std::max(1.0, std::abs(expected[i])) > 1e-9)
      std::fprintf(stderr, "hair GPU case %d: got %.17g expected %.17g\n",
                   i, got[i], expected[i]);
      return false;
  }
  return true;
}

bool renderHairGPU(const RenderConfig &cfg, const std::string &out,
                   const std::string &backend) {
  const auto quads = tessellateRibbons(cfg.scene, cfg.seed, cfg.width, cfg.height);
  RibbonQuad *dQuads = nullptr;
  float *dOut = nullptr;
  if (cudaMalloc(&dQuads, quads.size() * sizeof(RibbonQuad)) != 0 ||
      cudaMalloc(&dOut, (size_t)cfg.width * cfg.height * 3 * sizeof(float)) != 0) {
    std::fprintf(stderr, "hair_render: %s device unavailable; using CPU\n",
                 backend.c_str());
    if (dQuads) (void)cudaFree(dQuads);
    if (dOut) (void)cudaFree(dOut);
    return renderHairCPU(cfg, out);
  }
  (void)cudaMemcpy(dQuads, quads.data(), quads.size() * sizeof(RibbonQuad),
                   cudaMemcpyHostToDevice);
  const dim3 block(8, 8);
  const dim3 grid((cfg.width + 7) / 8, (cfg.height + 7) / 8);
  hairRenderKernel<<<grid, block>>>(dQuads, (int)quads.size(), cfg.width,
                                    cfg.height, dOut);
  std::vector<float> rgb((size_t)cfg.width * cfg.height * 3);
  (void)cudaMemcpy(rgb.data(), dOut, rgb.size() * sizeof(float),
                   cudaMemcpyDeviceToHost);
  (void)cudaFree(dQuads);
  (void)cudaFree(dOut);
  return writePPM(out, cfg.width, cfg.height, rgb);
}

#ifdef HAIR_GPU_STANDALONE
int main(int argc, char **argv) {
  if (argc != 2) {
    std::fprintf(stderr, "usage: hair_gpu_check <golden.csv>\n");
    return 2;
  }
  double absErr = 0.0, relErr = 0.0;
  if (!hairGpuSampleParity(argv[1], absErr, relErr)) {
    std::fprintf(stderr, "hair GPU parity FAILED\n");
    return 1;
  }
  std::printf("hair renderer GPU parity: worst |err| = %.3e, worst rel = %.3e\n",
              absErr, relErr);
  return 0;
}
#endif
