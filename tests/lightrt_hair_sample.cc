// LightRT's hair::sampleHair against the evaluation it must match.
//
// sampleHair draws with hair_chiang::chiangSample and returns
// bsdf_val = evalChiangHair (BCSDF * |cos theta_i|). Checks:
// 1. the returned pdf equals hair_chiang::chiangPdf at the returned direction (to
//    float rounding of Wi, which 1/cos theta_i amplifies near the fiber axis) and
//    bsdf_val equals evalChiangHair there;
// 2. E[bsdf_val / pdf] over sampleHair equals the stratified quadrature of
//    evalChiangHair over the sphere (both with sigma_a > 0, tints, cuticle tilt).
#include "common/hair_bsdf.hh"

#include <cmath>
#include <cstdio>
#include <random>

using namespace lightrt_common;

int main() {
  int fails = 0;
  std::mt19937 rng(20261208);
  std::uniform_real_distribution<float> u(0.0f, 1.0f);
  long zeroPdf = 0, badPdf = 0, nPdf = 0;
  double worstPdf = 0, worstF = 0, worstMean = 0;
  for (int cfg = 0; cfg < 4; ++cfg) {
    hair::HairParams hp{};
    hp.roughness_longitudinal = 0.3f + 0.15f * cfg;
    hp.roughness_azimuthal = 0.35f + 0.1f * cfg;
    hp.ior = 1.55f;
    hp.cuticle_angle = 2.0f + cfg;  // degrees
    hp.absorption = lightrt::Vec3(0.2f, 0.4f + 0.1f * cfg, 0.8f);
    hp.tintR = lightrt::Vec3(1.0f, 0.9f, 0.8f);
    const float tilt = 0.3f * cfg;
    const lightrt::Vec3 T(std::sin(tilt), std::cos(tilt) * 0.6f, std::cos(tilt) * 0.8f);
    lightrt::Vec3 ex = lightrt::Vec3(0.0f, 0.8f, -0.6f);
    ex = (ex - T * ex.dot(T)).normalize();
    const lightrt::Vec3 ey = T.cross(ex);
    const float go = std::asin(-0.7f + 0.4f * cfg), to = -0.5f + 0.3f * cfg;
    const lightrt::Vec3 N = (ex * std::cos(-go) + ey * std::sin(-go)).normalize();
    const lightrt::Vec3 Wo = (T * std::sin(to) + ex * std::cos(to)).normalize();

    // 1 + 2: sampler.
    const auto cp = hair::chiangParams(hp);
    auto d = [](const lightrt::Vec3 &v) { return hair_chiang::Vec3d{v.x, v.y, v.z}; };
    const auto st = hair_chiang::chiangSetup(cp, d(T.normalize()), d(N), d(Wo));
    const int ns = 400000;
    double mean[3] = {0, 0, 0};
    for (int i = 0; i < ns; ++i) {
      lightrt::Vec3 Wi, f;
      float pdf;
      if (!hair::sampleHair(hp, T, N, Wo, u(rng), u(rng), u(rng), u(rng), Wi, pdf, f)) continue;
      const double want = hair_chiang::chiangPdf(st, d(T.normalize()), d(Wi));
      if (!(want > 0)) { ++zeroPdf; continue; }
      const double rel = std::fabs(pdf - want) / want;
      ++nPdf;
      if (rel > 1e-3) ++badPdf;  // float Wi near the fiber axis (pdf ~ 1/cos theta_i)
      else worstPdf = std::fmax(worstPdf, rel);
      const lightrt::Vec3 g = hair::evalChiangHair(hp, T, N, Wi, Wo);
      worstF = std::fmax(worstF, std::fabs(f.y - g.y) / std::fmax(g.y, 1e-30f));
      mean[0] += f.x / pdf; mean[1] += f.y / pdf; mean[2] += f.z / pdf;
    }
    // Quadrature in (sin theta_i, phi) over evalChiangHair.
    const int nu = 1500, np = 720;
    double quad[3] = {0, 0, 0};
    for (int a = 0; a < nu; ++a) {
      const double s = -1 + (a + 0.5) * 2.0 / nu, c = std::sqrt(1 - s * s);
      for (int b = 0; b < np; ++b) {
        const double ph = (b + 0.5) * 2 * M_PI / np;
        const lightrt::Vec3 Wi = (T * float(s) + ex * float(c * std::cos(ph)) +
                                  ey * float(c * std::sin(ph))).normalize();
        const lightrt::Vec3 g = hair::evalChiangHair(hp, T, N, Wi, Wo);
        const double w = (2.0 / nu) * (2 * M_PI / np);  // d omega = d(sin theta) d phi
        quad[0] += g.x * w; quad[1] += g.y * w; quad[2] += g.z * w;
      }
    }
    for (int k = 0; k < 3; ++k) {
      mean[k] /= ns;
      worstMean = std::fmax(worstMean, std::fabs(mean[k] - quad[k]) / quad[k]);
    }
    std::printf("cfg %d: E[f/pdf] = %.5f %.5f %.5f, quadrature = %.5f %.5f %.5f\n", cfg,
                mean[0], mean[1], mean[2], quad[0], quad[1], quad[2]);
  }
  std::printf("sampleHair: worst pdf rel = %.3e, worst f rel = %.3e, worst mean rel = %.3e\n",
              worstPdf, worstF, worstMean);
  std::printf("pdf rel > 1e-3 (float direction rounding): %ld of %ld; chiangPdf = 0: %ld\n",
              badPdf, nPdf, zeroPdf);
  if (!(worstPdf < 1e-3) || badPdf + zeroPdf > nPdf / 10000) ++fails;
  if (!(worstF < 1e-5)) ++fails;
  if (!(worstMean < 1e-2)) ++fails;
  std::printf("%s\n", fails ? "FAIL" : "ok");
  return fails ? 1 : 0;
}
