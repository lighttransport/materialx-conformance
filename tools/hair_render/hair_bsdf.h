// CPU reference kernel for the verified MaterialX Chiang hair BSDF.
// Transcribed from hairMp / hairAzimuthUnit / hairAttenuation in HairSpec and
// from the Python oracle tests/hair_full_reference.py. No new math is claimed.
#pragma once

struct HairParams {
  double eta, sigma;
  double vR, vTT, vTRT;
  double s, alpha;
  double ti, to, go, gt, x;
};

double hairI0(double z);
double hairFresnel(double eta, double c);
double hairMp(double v, double si, double ci, double so, double co);
double hairResponse(const HairParams &p);
