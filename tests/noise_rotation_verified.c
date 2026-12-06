/* Native check of NoiseRotationConcrete (rot2_verified_error_unit,
 * unified3d_verified_error_unit).
 *
 * Evaluates the unified-noise jitter rotation in binary32 with the operation
 * order of lightrt mtlx_eval.c (OP_UNIFIEDNOISE2D/3D) and the verified
 * sin/cos backend, then compares each coordinate with the exact rotation by
 * (j - 1) * 500 pi (MPFR-256) about the exact axis (0.1, 1, 0) / sqrt(1.01).
 * Required: 2D error <= (|x|+|y|)/790, 3D error <= (|x|+|y|+|z|)/390 for
 * |j| <= 1, the bounds proved in Lean. Also prints the worst observed ratio.
 */
#include "verified_math.h"
#include "verified_float.h"
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define PREC 256

static uint32_t bits_of(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }
static float float_of(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }

static int vsincos(float a, float *s, float *c) {
    MtlxVerifiedSinCos out;
    if (!mtlx_verified_sincos(bits_of(a), &out) || out.invalid) return 0;
    *s = float_of(out.sin_bits); *c = float_of(out.cos_bits);
    return 1;
}

static uint32_t rng = 0x12345678u;
static float urand(void) { rng = rng * 1664525u + 1013904223u; return (float)(rng >> 8) / 16777216.0f; }

static mpfr_t th, mc, ms, t0, t1, t2, ax, ay, az, dot;

static double err_vs(float v, mpfr_t exact) {
    mpfr_set_flt(t0, v, MPFR_RNDN);
    mpfr_sub(t0, t0, exact, MPFR_RNDN);
    return fabs(mpfr_get_d(t0, MPFR_RNDU));
}

int main(void) {
    if (!mtlx_verified_float_supported()) return 77;
    mpfr_inits2(PREC, th, mc, ms, t0, t1, t2, ax, ay, az, dot, (mpfr_ptr)0);
    /* exact axis */
    mpfr_set_ui(t1, 101, MPFR_RNDN); mpfr_div_ui(t1, t1, 100, MPFR_RNDN); mpfr_sqrt(t1, t1, MPFR_RNDN);
    mpfr_set_ui(ax, 1, MPFR_RNDN); mpfr_div_ui(ax, ax, 10, MPFR_RNDN); mpfr_div(ax, ax, t1, MPFR_RNDN);
    mpfr_ui_div(ay, 1, t1, MPFR_RNDN); mpfr_set_zero(az, 1);
    /* binary32 axis exactly as v3_normalize(v3_make(.1f,1,0)) */
    float a0 = .1f, l = sqrtf(a0 * a0 + 1.0f * 1.0f + 0.0f * 0.0f), inv = 1.0f / l;
    float axf = a0 * inv, ayf = 1.0f * inv, azf = 0.0f * inv;
    double worst2 = 0, worst3 = 0;
    long cases = 0;
    for (int k = 0; k < 400000; ++k) {
        float j = k < 2001 ? -1.0f + (float)k / 1000.0f : 2.0f * urand() - 1.0f;
        float x = 200.0f * urand() - 100.0f, y = 200.0f * urand() - 100.0f, z = 200.0f * urand() - 100.0f;
        if (k % 7 == 0) { x *= 1e-3f; z *= 1e3f; }
        float angle = (j - 1) * 90000.0f, rad = angle * (float)M_PI / 180.0f, cs, sn;
        if (!vsincos(rad, &sn, &cs)) { fprintf(stderr, "FAIL: sincos\n"); return 1; }
        /* exact angle (j - 1) * 500 pi */
        mpfr_const_pi(th, MPFR_RNDN);
        mpfr_mul_ui(th, th, 500, MPFR_RNDN);
        mpfr_set_flt(t0, j, MPFR_RNDN); mpfr_sub_ui(t0, t0, 1, MPFR_RNDN);
        mpfr_mul(th, th, t0, MPFR_RNDN);
        mpfr_sin_cos(ms, mc, th, MPFR_RNDN);
        /* 2D */
        float o1 = x * cs - y * sn, o2 = x * sn + y * cs;
        mpfr_set_flt(t1, x, MPFR_RNDN); mpfr_mul(t1, t1, mc, MPFR_RNDN);
        mpfr_set_flt(t2, y, MPFR_RNDN); mpfr_mul(t2, t2, ms, MPFR_RNDN);
        mpfr_sub(t1, t1, t2, MPFR_RNDN);
        double e1 = err_vs(o1, t1);
        mpfr_set_flt(t1, x, MPFR_RNDN); mpfr_mul(t1, t1, ms, MPFR_RNDN);
        mpfr_set_flt(t2, y, MPFR_RNDN); mpfr_mul(t2, t2, mc, MPFR_RNDN);
        mpfr_add(t1, t1, t2, MPFR_RNDN);
        double e2 = err_vs(o2, t1);
        double m2 = fabs((double)x) + fabs((double)y);
        double r2 = fmax(e1, e2) / m2;
        if (fmax(e1, e2) > m2 / 790.0) { fprintf(stderr, "FAIL 2D j=%a x=%a y=%a err=%g\n", j, x, y, fmax(e1, e2)); return 1; }
        if (r2 > worst2) worst2 = r2;
        /* 3D, mtlx_eval.c order */
        float d = axf * x + ayf * y + azf * z, f = d * (1 - cs);
        float cx = ayf * z - azf * y, cy = azf * x - axf * z, cz = axf * y - ayf * x;
        float p[3] = {x * cs + cx * sn + axf * f, y * cs + cy * sn + ayf * f, z * cs + cz * sn + azf * f};
        float q[3] = {x, y, z};
        mpfr_t *A[3] = {&ax, &ay, &az};
        mpfr_set_zero(dot, 1);
        for (int i = 0; i < 3; ++i) { mpfr_set_flt(t1, q[i], MPFR_RNDN); mpfr_fma(dot, *A[i], t1, dot, MPFR_RNDN); }
        double m3 = m2 + fabs((double)z), e3 = 0;
        for (int i = 0; i < 3; ++i) {
            int a = (i + 1) % 3, b = (i + 2) % 3;
            /* cross(axis, p)_i = A_a p_b - A_b p_a */
            mpfr_set_flt(t1, q[b], MPFR_RNDN); mpfr_mul(t1, t1, *A[a], MPFR_RNDN);
            mpfr_set_flt(t2, q[a], MPFR_RNDN); mpfr_mul(t2, t2, *A[b], MPFR_RNDN);
            mpfr_sub(t1, t1, t2, MPFR_RNDN); mpfr_mul(t1, t1, ms, MPFR_RNDN);
            mpfr_set_flt(t2, q[i], MPFR_RNDN); mpfr_mul(t2, t2, mc, MPFR_RNDN);
            mpfr_add(t1, t1, t2, MPFR_RNDN);
            mpfr_ui_sub(t2, 1, mc, MPFR_RNDN); mpfr_mul(t2, t2, dot, MPFR_RNDN); mpfr_mul(t2, t2, *A[i], MPFR_RNDN);
            mpfr_add(t1, t1, t2, MPFR_RNDN);
            e3 = fmax(e3, err_vs(p[i], t1));
        }
        if (e3 > m3 / 390.0) { fprintf(stderr, "FAIL 3D j=%a err=%g\n", j, e3); return 1; }
        if (e3 / m3 > worst3) worst3 = e3 / m3;
        ++cases;
    }
    mpfr_clears(th, mc, ms, t0, t1, t2, ax, ay, az, dot, (mpfr_ptr)0);
    printf("PASS: %ld jitter/point cases; worst 2D err/M %.4g (bound 1/790=%.4g), "
           "worst 3D err/M %.4g (bound 1/390=%.4g)\n", cases, worst2, 1 / 790.0, worst3, 1 / 390.0);
    return 0;
}
