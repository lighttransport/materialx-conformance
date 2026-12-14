// EXT-SUPPORT: EXT-003 -- measure the binary32 error of the sampled reflection direction.
//
// Compares the model's visible-normal sampler and reflection in strict binary32 with 80-bit
// long double on the same input words. A search, not a proof: the worst case may be larger.
// This is a transcription of the model, not the renderer's code.
//
//   cc -std=c11 -O2 -ffp-contract=off -fno-fast-math scripts/lightbsdf-direction-error.c -lm
//
// Takes a few minutes on one core. Needs an 80-bit (or wider) long double.
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>

_Static_assert(FLT_EVAL_METHOD == 0 && LDBL_MANT_DIG >= 64, "requires binary32 and 80-bit");

#define SAMPLER(NAME, T, SQ, SIN, COS, TWO_PI)                                   \
static void NAME(T a, const T v[3], T u, T w, T wi[3]) {                         \
    T s[3] = {a*v[0], a*v[1], v[2]};                                             \
    T n = SQ(s[0]*s[0] + s[1]*s[1] + s[2]*s[2]);                                 \
    for (int i = 0; i < 3; ++i) s[i] /= n;                                       \
    T z = (1 - w)*(1 + s[2]) - s[2];                                             \
    T q = 1 - z*z; T r = SQ(q > 0 ? q : 0);                                      \
    T phi = TWO_PI*u;                                                            \
    T h[3] = {a*(r*COS(phi) + s[0]), a*(r*SIN(phi) + s[1]), z + s[2]};           \
    if (h[2] < 0) h[2] = 0;                                                      \
    n = SQ(h[0]*h[0] + h[1]*h[1] + h[2]*h[2]);                                   \
    for (int i = 0; i < 3; ++i) h[i] /= n;                                       \
    T d = v[0]*h[0] + v[1]*h[1] + v[2]*h[2];                                     \
    for (int i = 0; i < 3; ++i) wi[i] = 2*d*h[i] - v[i];                         \
}
SAMPLER(sample32, float, sqrtf, sinf, cosf, 6.2831853071795864769f)
SAMPLER(sample80, long double, sqrtl, sinl, cosl, 6.2831853071795864769L)

static uint64_t state = 0x9e3779b97f4a7c15ull;
static uint32_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state >> 32; }
static float grid(void) { return (rnd() >> 8) * 0x1p-24f; }

static void random_search(void) {
    const float alphas[] = {1.f/64, 1.f/16, 0.25f, 0.5f, 1.f};
    const float mus[] = {1.f/64, 1.f/16, 0.25f, 0.5f, 1.f};
    const long N = 4000000;
    printf("alpha    mu       max |err|   >1e-5 ppm  >1e-3 ppm   u_worst w_worst\n");
    for (int i = 0; i < 5; ++i) for (int j = 0; j < 5; ++j) {
        float a = alphas[i], mu = mus[j];
        float v[3] = {sqrtf(1 - mu*mu), 0, mu};
        long double vl[3] = {v[0], v[1], v[2]};
        double worst = 0; float wu = 0, ww = 0; long c5 = 0, c3 = 0, bad = 0;
        for (long k = 0; k < N; ++k) {
            float u = grid(), w = grid();
            float x[3]; long double y[3];
            sample32(a, v, u, w, x);
            sample80(a, vl, u, w, y);
            long double e = 0;
            for (int t = 0; t < 3; ++t) e += (x[t] - y[t])*(x[t] - y[t]);
            double d = sqrtl(e);
            if (!(d == d)) { ++bad; continue; }
            if (d > worst) { worst = d; wu = u; ww = w; }
            c5 += d > 1e-5; c3 += d > 1e-3;
        }
        printf("%-8.5f %-8.5f %.2e    %9.1f %9.1f   %.5f %.7f%s\n", a, mu, worst,
               1e6*c5/N, 1e6*c3/N, wu, ww, bad ? "  NaN!" : "");
        if (bad) printf("  %ld NaN samples\n", bad);
    }
}

static void corner_search(void) {
    // corner: u within 2^-9 of one half, the last 4096 grid values of w
    printf("alpha    mu       corner max  w=1-2^-24,u=.5\n");
    const float alphas[] = {1.f/64, 1.f/32, 1.f/16, 0.25f, 1.f};
    const float mus[] = {1.f/64, 0.25f, 0.5f, 0.75f, 0.9f, 1.f};
    for (int i = 0; i < 5; ++i) for (int j = 0; j < 6; ++j) {
        float a = alphas[i], mu = mus[j];
        float v[3] = {sqrtf(1 - mu*mu), 0, mu};
        long double vl[3] = {v[0], v[1], v[2]};
        double worst = 0, edge = 0;
        for (int k = -32768; k <= 32768; k += 16) for (int m = 1; m <= 4096; ++m) {
            float u = 0.5f + k*0x1p-24f, w = 1 - m*0x1p-24f;
            float x[3]; long double y[3], e = 0;
            sample32(a, v, u, w, x); sample80(a, vl, u, w, y);
            for (int t = 0; t < 3; ++t) e += (x[t]-y[t])*(x[t]-y[t]);
            double d = sqrtl(e);
            if (d > worst) worst = d;
            if (k == 0 && m == 1) edge = d;
        }
        printf("%-8.5f %-8.5f %.2e    %.2e\n", a, mu, worst, edge);
    }
}

int main(void) {
    random_search();
    corner_search();
}
