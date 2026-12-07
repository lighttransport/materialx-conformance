// Geometric checks of LightRT's renderer entry point hair_chiang::chiangEval.
//
// 1. Angle extraction: for directions and normals built from known
//    (theta_i, theta_o, phi, gamma_o), chiangEval must equal the per-lobe spec
//    sum (PBRSpec L2379-2477) assembled from those angles.
// 2. White furnace: with sigma_a = 0 and unit tints the lobe attenuations sum to
//    F + (1-F)^2 (1 + F + F^2/(1-F)) = 1, so the integral of chiangEval over the
//    sphere of incident directions is 1 for every exit direction and offset h.
#include "common/hair_chiang.hh"

#include <cmath>
#include <cstdio>
#include <algorithm>
#include <random>

using namespace lightrt_common::hair_chiang;

namespace {

Vec3d add3(Vec3d a, Vec3d b, Vec3d c) {
  return {a.x + b.x + c.x, a.y + b.y + c.y, a.z + b.z + c.z};
}

struct Frame {
  Vec3d T, ex, ey;
};

Frame frame(double tilt) {
  // A tangent that is not axis aligned, with an orthonormal completion.
  Vec3d T = {std::sin(tilt), std::cos(tilt) * 0.6, std::cos(tilt) * 0.8};
  Vec3d a = {0.0, 0.8, -0.6};
  Vec3d ex = sub(a, scale(T, dot(a, T)));
  ex = scale(ex, 1.0 / std::sqrt(dot(ex, ex)));
  return {T, ex, cross(T, ex)};
}

Vec3d dir(const Frame &f, double theta, double phi) {
  return add3(scale(f.T, std::sin(theta)), scale(f.ex, std::cos(theta) * std::cos(phi)),
              scale(f.ey, std::cos(theta) * std::sin(phi)));
}

// Independent per-lobe assembly from explicit angles.
double expected(const Params &p, int c, double ti, double to, double phi, double go) {
  const double so = std::sin(to), co = std::cos(to);
  const double etaP = std::sqrt(p.ior * p.ior - so * so) / co;
  const double gt = std::asin(std::sin(go) / etaP);
  const double cosT = std::sqrt(1.0 - (so / p.ior) * (so / p.ior));
  const double f = fresnel(p.ior, co * std::cos(go));
  const double t = std::exp(-p.absorption[c] * 2.0 * std::cos(gt) / cosT);
  const double a[4] = {f, (1 - f) * (1 - f) * t, (1 - f) * (1 - f) * f * t * t,
                       (1 - f) * (1 - f) * f * f * t * t * t / (1 - f * t)};
  const double alpha = kPi * p.cuticle - kPi / 2;
  const double v[4] = {p.vR, p.vTT, p.vTRT, p.vTRT};
  const double s[3] = {p.sR, p.sTT, p.sTRT};
  const double tis[4] = {ti + 2 * alpha, ti - alpha, ti - 4 * alpha, ti};
  const double *tint[4] = {p.tintR, p.tintTT, p.tintTRT, p.tintTRT};
  double acc = 0;
  for (int k = 0; k < 4; ++k) {
    double n = 1 / (2 * kPi);
    if (k < 3) {
      double d = phi - (2 * k * gt - 2 * go + k * kPi);
      d = std::remainder(d, 2 * kPi);
      n = trimmedLogistic(d, s[k] * std::sqrt(kPi / 8));
    }
    acc += tint[k][c] * a[k] * longitudinal(v[k], std::sin(tis[k]), std::cos(tis[k]), so, co) * n;
  }
  return acc;
}

}  // namespace

int main() {
  std::mt19937 rng(20261208);
  std::uniform_real_distribution<double> u(0.0, 1.0);
  int fails = 0;

  // 1. Angle extraction.
  double worstRel = 0;
  for (int i = 0; i < 2000; ++i) {
    Params p;
    p.ior = 1.3 + 0.8 * u(rng);
    roughnessFromArtist(0.15 + 0.5 * u(rng), 0.15 + 0.5 * u(rng), 0.5, 2.0, p);
    p.cuticle = 0.45 + 0.1 * u(rng);
    for (int c = 0; c < 3; ++c) {
      p.absorption[c] = 0.6 * u(rng);
      p.tintR[c] = 0.5 + 0.5 * u(rng);
      p.tintTT[c] = 0.5 + 0.5 * u(rng);
      p.tintTRT[c] = 0.5 + 0.5 * u(rng);
    }
    const Frame f = frame(2 * u(rng) - 1);
    const double to = 2.4 * u(rng) - 1.2, ti = 2.4 * u(rng) - 1.2;
    const double phi = 2 * kPi * u(rng) - kPi;
    const double go = std::asin(1.98 * u(rng) - 0.99);
    const Vec3d Wo = dir(f, to, 0.0), Wi = dir(f, ti, phi);
    const Vec3d N = add3(scale(f.ex, std::cos(-go)), scale(f.ey, std::sin(-go)), {0, 0, 0});
    double got[3];
    chiangEval(p, f.T, N, Wi, Wo, got);
    for (int c = 0; c < 3; ++c) {
      const double want = expected(p, c, ti, to, phi, go);
      const double rel = std::fabs(got[c] - want) / std::fmax(std::fabs(want), 1e-300);
      if (want > 1e-200) worstRel = std::fmax(worstRel, rel);
    }
  }
  std::printf("chiangEval angle extraction: 2000 samples, worst rel = %.3e\n", worstRel);
  if (!(worstRel < 1e-9)) ++fails;

  // 2. White furnace (sigma_a = 0, unit tints): integral over incident directions = 1.
  double worstE = 0;
  for (int cfg = 0; cfg < 6; ++cfg) {
    Params p;
    p.ior = 1.55;
    roughnessFromArtist(0.3 + 0.1 * cfg, 0.3 + 0.1 * cfg, 0.5, 2.0, p);
    p.cuticle = 0.5;  // the tilt shift theta_i + (2-3p) alpha is not energy preserving
    const Frame f = frame(0.3 * cfg);
    const double to = -0.6 + 0.25 * cfg, go = std::asin(-0.8 + 0.3 * cfg);
    const Vec3d Wo = dir(f, to, 0.0);
    const Vec3d N = add3(scale(f.ex, std::cos(-go)), scale(f.ey, std::sin(-go)), {0, 0, 0});
    // Stratified quadrature in (sin theta_i, phi): d omega = d(sin theta) d phi.
    const int nu = 2000, np = 720;
    double sum = 0;
    for (int a = 0; a < nu; ++a) {
      const double su = -1 + (a + 0.5) * 2.0 / nu;
      const double ti = std::asin(su);
      for (int b = 0; b < np; ++b) {
        const double phi = -kPi + (b + 0.5) * 2 * kPi / np;
        double out[3];
        chiangEval(p, f.T, N, dir(f, ti, phi), Wo, out);
        sum += out[0];
      }
    }
    const double E = sum * (2.0 / nu) * (2 * kPi / np);
    std::printf("white furnace cfg %d (theta_o=%.2f, h=%.2f): E = %.6f\n", cfg, to,
                std::sin(go), E);
    worstE = std::fmax(worstE, std::fabs(E - 1));
  }
  std::printf("white furnace: worst |E - 1| = %.3e\n", worstE);
  if (!(worstE < 1e-6)) ++fails;

  // 3. Sampler: pdf normalization, and unbiased estimate of the integral of f.
  double worstPdf = 0, worstEst = 0, worstBin = 0;
  for (int cfg = 0; cfg < 4; ++cfg) {
    Params p;
    p.ior = 1.4 + 0.15 * cfg;
    roughnessFromArtist(0.25 + 0.12 * cfg, 0.25 + 0.12 * cfg, 0.5, 2.0, p);
    p.cuticle = cfg == 0 ? 0.5 : 0.5 + 0.02 * cfg;
    for (int c = 0; c < 3; ++c) p.absorption[c] = 0.1 * (c + cfg);
    const Frame f = frame(0.4 * cfg - 0.5);
    const double to = -0.5 + 0.35 * cfg, go = std::asin(-0.6 + 0.4 * cfg);
    const Vec3d Wo = dir(f, to, 0.0);
    const Vec3d N = add3(scale(f.ex, std::cos(-go)), scale(f.ey, std::sin(-go)), {0, 0, 0});
    const Setup st = chiangSetup(p, f.T, N, Wo);
    // Quadrature in (sin theta_i, phi) of pdf and of f (channel 0), on a 24x24 bin grid.
    const int nu = 1200, np = 720, B = 24;
    double P = 0, F = 0, binP[B][B] = {};
    for (int a = 0; a < nu; ++a) {
      const double su = -1 + (a + 0.5) * 2.0 / nu;
      for (int b = 0; b < np; ++b) {
        const double phi = -kPi + (b + 0.5) * 2 * kPi / np;
        const Vec3d Wi = dir(f, std::asin(su), phi);
        double out[3];
        chiangEval(p, f.T, N, Wi, Wo, out);
        const double pd = chiangPdf(st, f.T, Wi) * (2.0 / nu) * (2 * kPi / np);
        P += pd;
        F += out[0] * (2.0 / nu) * (2 * kPi / np);
        binP[a * B / nu][b * B / np] += pd;
      }
    }
    // Monte Carlo with the sampler.
    const int ns = 400000;
    double est = 0, binC[B][B] = {};
    for (int i = 0; i < ns; ++i) {
      Vec3d Wi;
      double pd;
      if (!chiangSample(st, f.T, u(rng), u(rng), u(rng), u(rng), Wi, pd)) continue;
      double out[3];
      chiangEval(p, f.T, N, Wi, Wo, out);
      est += out[0] / pd;
      const double su = std::fmax(-1.0, std::fmin(1.0 - 1e-15, dot(Wi, f.T)));
      double phi = std::atan2(dot(Wi, f.ey), dot(Wi, f.ex));
      const int a = std::min(B - 1, int((su + 1) / 2 * B));
      const int b = std::min(B - 1, int((phi + kPi) / (2 * kPi) * B));
      binC[a][b] += 1.0 / ns;
    }
    est /= ns;
    double bin = 0;
    for (int a = 0; a < B; ++a)
      for (int b = 0; b < B; ++b)
        if (binP[a][b] > 1e-4)  // z-score of the bin count against the pdf mass
          bin = std::fmax(bin, std::fabs(binC[a][b] - binP[a][b]) * ns / std::sqrt(binP[a][b] * ns));
    std::printf("sampler cfg %d (cuticle %.2f): int pdf = %.6f, int f = %.6f, MC f/pdf = %.6f,"
                " worst bin z = %.2f\n", cfg, p.cuticle, P, F, est, bin);
    if (cfg == 0) worstPdf = std::fmax(worstPdf, std::fabs(P - 1));
    if (P > 1 + 1e-4) worstPdf = std::fmax(worstPdf, P - 1);
    worstEst = std::fmax(worstEst, std::fabs(est / F - 1));
    worstBin = std::fmax(worstBin, bin);
  }
  std::printf("sampler: |int pdf - 1| (untilted) / excess = %.3e, worst MC rel = %.3e, "
              "worst bin z = %.2f\n", worstPdf, worstEst, worstBin);
  if (!(worstPdf < 1e-4) || !(worstEst < 1e-2) || !(worstBin < 5.0)) ++fails;

  // 4. Absorption utility nodes vs. independent (Python) evaluations of
  //    HairSpec.hairAbsorptionFromColor / hairAbsorptionFromMelanin.
  {
    const double col[3][3] = {{0.6, 0.3, 0.1}, {1.0, 0.0, 0.5}, {0.9, 0.002, 1.3}};
    const double beta[3] = {0.2, 0.7, 1.0};
    const double wantC[3][3] = {{0.007369663429669935, 0.04093885202649068, 0.149738570801418},
                                {0.0, 2.1075266129903962, 0.02122023077657307},
                                {0.000974559188778759, 3.39062639819805, 0.0}};
    const double eu[3] = {0.657704, 0.498077, 0.254107}, ph[3] = {0.829444, 0.67032, 0.349938};
    const double conc[3] = {0.25, 0.8, 1.0}, red[3] = {0.5, 0.1, 0.9};
    const double wantM[3][3] = {{0.08716766494261516, 0.15779371226648936, 0.3480951816437209},
                                {0.6370159046380454, 1.0739787925056745, 2.153427580885306},
                                {1.9360111851232626, 3.9576843755403672, 9.965582192834495}};
    double worst = 0;
    for (int k = 0; k < 3; ++k) {
      double a[3], m[3];
      absorptionFromColor(col[k], beta[k], a);
      absorptionFromMelanin(conc[k], red[k], eu, ph, m);
      for (int c = 0; c < 3; ++c) {
        worst = std::fmax(worst, std::fabs(a[c] - wantC[k][c]) / std::fmax(1.0, wantC[k][c]));
        worst = std::fmax(worst, std::fabs(m[c] - wantM[k][c]) / std::fmax(1.0, wantM[k][c]));
      }
    }
    std::printf("absorption utilities: worst rel = %.3e\n", worst);
    if (!(worst < 1e-12)) ++fails;
  }

  std::printf("lightrt hair geometry: %s\n", fails ? "FAILED" : "PASSED");
  return fails ? 1 : 0;
}
