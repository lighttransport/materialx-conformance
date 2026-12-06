#include "hair_bsdf.h"

#include <cmath>

namespace {
constexpr double kPi = 3.14159265358979323846;
constexpr int kI0Terms = 400;
}

double hairI0(double z) {
  const double a = z * z / 4.0;
  double term = 1.0;
  double acc = 1.0;
  for (int k = 0; k < kI0Terms; ++k) {
    term *= a / static_cast<double>((k + 1) * (k + 1));
    acc += term;
  }
  return acc;
}

double hairFresnel(double eta, double c) {
  if (eta * eta + c * c < 1.0) return 1.0;
  const double g = std::sqrt(eta * eta + c * c - 1.0);
  const double r = (g - c) / (g + c);
  const double q = (c * (g + c) - 1.0) / (c * (g - c) + 1.0);
  return 0.5 * r * r * (1.0 + q * q);
}

namespace {
double logisticCdf(double x, double s) {
  return 1.0 / (1.0 + std::exp(-x / s));
}

double trim(double s) {
  return logisticCdf(kPi, s) - logisticCdf(-kPi, s);
}
}

double hairMp(double v, double si, double ci, double so, double co) {
  return std::exp(-(si * so) / v) * hairI0(ci * co / v) /
         (2.0 * v * std::sinh(1.0 / v));
}

double hairResponse(const HairParams &p) {
  const double co = std::cos(p.go);
  const double cot = std::cos(p.gt);
  const double so = std::sin(p.to);
  const double cto = std::cos(p.to);
  const double thetaT = so / p.eta;  // sin(theta_t), PBRSpec L2457
  const double ctt = std::sqrt(1.0 - thetaT * thetaT);
  const double f = hairFresnel(p.eta, cto * co);
  const double t = std::exp(-p.sigma * (2.0 * cot / ctt));
  const double oneF = 1.0 - f;

  const double aR = f;
  const double aTT = oneF * oneF * t;
  const double aTRT = oneF * oneF * f * t * t;
  const double aTRRTP = oneF * oneF * f * f * t * t * t / (1.0 - f * t);

  const double vs[4] = {p.vR, p.vTT, p.vTRT, p.vTRT};
  const double shifted[4] = {p.ti + 2.0 * p.alpha, p.ti - p.alpha,
                             p.ti - 4.0 * p.alpha, p.ti};
  const double m[4] = {
      hairMp(vs[0], std::sin(shifted[0]), std::cos(shifted[0]), so, cto),
      hairMp(vs[1], std::sin(shifted[1]), std::cos(shifted[1]), so, cto),
      hairMp(vs[2], std::sin(shifted[2]), std::cos(shifted[2]), so, cto),
      hairMp(vs[3], std::sin(shifted[3]), std::cos(shifted[3]), so, cto)};

  const double sp = p.s * std::sqrt(kPi / 8.0);
  const double e = std::exp(-p.x / sp);
  const double n = e / (sp * (1.0 + e) * (1.0 + e)) / trim(sp);
  const double nUniform = 1.0 / (2.0 * kPi);

  return aR * m[0] * n + aTT * m[1] * n + aTRT * m[2] * n +
         aTRRTP * m[3] * nUniform;
}
