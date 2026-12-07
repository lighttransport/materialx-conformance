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

  std::printf("lightrt hair geometry: %s\n", fails ? "FAILED" : "PASSED");
  return fails ? 1 : 0;
}
