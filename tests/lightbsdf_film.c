// Replay LightBsdfFilmGrazing and LightBsdfFilmStack32 against LightRT.
// Compile with -ffp-contract=off -fno-fast-math and the mtlxrender include path.
#include "lightbsdf.h"
#include <float.h>
#include <stdio.h>

_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && FLT_MAX_EXP == 128 && FLT_MIN_EXP == -125 &&
               FLT_EVAL_METHOD == 0, "requires binary32 arithmetic");

static int check(const char *name, float got, float want) {
    if (got == want) return 0;
    fprintf(stderr, "%s returned %a, expected %a\n", name, got, want);
    return 1;
}

// Synthetic digit vectors exercise the lower normal boundary even when
// no optical input is known to produce a numerator of one.
static int scale_limits(void) {
    for (int pattern = 0; pattern < 16; ++pattern) {
        volatile float value = 0;
        for (int j = 0; j < 14; ++j) {
            int digit = pattern == 15 ? 511 : j == pattern;
            float sum = value + (float)digit;
            value = sum / 512.0f;
            if ((double)value != ldexp((double)sum,-9) ||
                (value != 0 && value < FLT_MIN)) {
                fprintf(stderr, "scale pattern %d digit %d sum %a result %a\n",
                        pattern, j, sum, value);
                return 1;
            }
        }
        if (pattern == 0 && check("minimum normal", value, FLT_MIN)) return 1;
        for (int s = -1; s <= 1; s += 2) {
            float result = (float)s * value * 256.0f;
            if ((double)result != ldexp(s*(double)value,8)) {
                fprintf(stderr, "scale pattern %d sign %d result %a\n", pattern, s, result);
                return 1;
            }
        }
    }
    return 0;
}

static int coupled_guard(void) {
    // LightBsdfFilmCoupled.lean. The same Snell root determines both
    // amplitudes and the thickness for one turn at 600 nm.
    double t = 1.0 / 8001000;
    double normal = 1.875 * (1 + t*t) / (1 - t*t);
    float c = (float)(1.875 * 2*t / (1 - t*t));
    float d = (float)(600 / normal);
    float f = 2.125f;
    float a = f * sqrtf(((f-1)*(f+1) + c*c) / (f*f));
    float re = c*c;
    float qr = sqrtf(0.5f * (sqrtf(re*re) + re));
    float r = (c-a)/(c+a), x = (a*a-qr*qr)/((a+qr)*(a+qr));
    int failed = check("coupled s", lb_airy_c(r, x, 0, 1, 0), 0);
    failed |= check("coupled unpolarized", lb_film_metal(1, 0, c, f, d, 600), 0);
    return failed;
}

// Symmetric terminals. At critical incidence the scaled sine tends to
// the vacuum phase. Below it the scaled layer uses a hyperbolic tangent.
static int low_index(float n) {
    LbStack s = {{1}, {100}};
    double c = 0.6, q2 = 1 - n*n*(1-c*c);
    double phase = 2 * acos(-1.0) * 100 / 600;
    double v = n == 1.25f ? phase : tanh(phase*sqrt(-q2))/sqrt(-q2);
    double want = 0;
    for (int p = 0; p < 2; ++p) {
        double a = p ? c/n : c*n;
        double x = (a*a-q2)*v, y = (a*a+q2)*v;
        want += 0.5*x*x/(4*a*a+y*y);
    }
    float got = lb_stack_power(s, 0, n, n, 0, (float)c, 600);
    if (fabs(got-want) <= 1e-6) return 0;
    fprintf(stderr, "low index n=%g returned %a, expected %.12g\n", n, got, want);
    return 1;
}

// Sweep both sides of critical incidence with adjacent binary32 indices.
// Use double for the independent Snell and Fresnel reference.
static int adjacent_indices(void) {
    LbStack empty = {0};
    const float indices[] = {0x1.000002p0f, 1.25f, 1.5f, 1.75f, 2.25f};
    double worst = 0;
    for (int i = 0; i < 5; ++i) {
        double a = indices[i], b = nextafterf(indices[i], 0);
        double critical = sqrt(1 - b*b/(a*a));
        for (int j = -32; j <= 32; ++j) {
            if (!j) continue;
            double c = i == 0 ? (32+j/8.0)/65536 : (float)(critical*(1+j/256.0));
            double q2 = b*b - a*a*(1-c*c), want = 1;
            if (q2 > 0) {
                double q = sqrt(q2);
                double s = (a*c-q)/(a*c+q);
                double p = (b*b*c-a*q)/(b*b*c+a*q);
                want = (s*s+p*p)/2;
            }
            float got = lb_stack_power(empty, 0, (float)a, (float)b, 0, (float)c, 600);
            if (!(fabs(got-want) < 2e-5)) {
                fprintf(stderr, "near critical n0=%a n=%a c=%a got %.9g expected %.9g\n",
                        a, b, c, got, want);
                return 1;
            }
            worst = fmax(worst, fabs(got-want));
        }
    }
    printf("320 near-critical samples, max absolute error %.3g\n", worst);
    return 0;
}

// Supply a sentinel estimate to distinguish bypass from recomputation
// at each open or closed boundary of the critical guard.
static int critical_cutoffs(void) {
    float i = nextafterf(1, 2), lo = 0x1p-13f, t = 0.00001f;
    float below = nextafterf(lo, 0), inside = nextafterf(t, 0);
    int failed = check("below cosine cutoff", lb_critical_q2(i,1,below,0), 0);
    failed |= check("normal incidence", lb_critical_q2(i,1,1,0), 0);
    for (int s = -1; s <= 1; s += 2) {
        failed |= check("at estimate cutoff", lb_critical_q2(i,1,lo,s*t), s*t);
        float got = lb_critical_q2(i,1,lo,s*inside);
        double q = 1 - (double)i*i*(1-(double)lo*lo);
        if (!(fabs(got-q) <= 3e-7*fabs(q))) {
            fprintf(stderr, "critical cutoff got %a expected %a\n", got, q);
            failed = 1;
        }
    }
    return failed;
}

#if defined(__SIZEOF_INT128__)
static double exact_q2(float i, float n, float c) {
    __int128 a = i*0x1p23f, b = n*0x1p23f, x = c*0x1p36f;
    __int128 num = (a*x)*(a*x) - ((a*a-b*b)<<72);
    return ldexp((double)num, -118);
}

// Force the integer path with a zero estimate. Exercise mantissas full
// of ones, powers of two and both signs well beyond the usual cutoff.
static int integer_limits(void) {
    const float index[] = {1, nextafterf(1,2), nextafterf(2,1), 2,
                           nextafterf(2,3), nextafterf(3,2), 3};
    const float angle[] = {0x1p-13f, nextafterf(0x1p-13f,1), nextafterf(0x1p-12f,0),
                           nextafterf(0.5f,0), 0.5f, nextafterf(0.5f,1), nextafterf(1,0)};
    int count = 0;
    for (size_t a = 1; a < sizeof index / sizeof *index; ++a)
        for (size_t b = 0; b < a; ++b)
            for (size_t k = 0; k < sizeof angle / sizeof *angle; ++k) {
                float i = index[a], n = index[b], c = angle[k];
                float got = lb_critical_q2(i,n,c,0);
                double want = exact_q2(i,n,c);
                if (!(fabs(got-want) <= 8.35e-7*fabs(want))) {
                    fprintf(stderr, "integer limits i=%a n=%a c=%a got %a expected %a\n",
                            i,n,c,got,want);
                    return 1;
                }
                ++count;
            }
    printf("%d forced integer boundary cases\n", count);
    return 0;
}

// Independent wide integer oracle. Sample the rounded critical cosine
// and two neighbors on each side for both close and distant indices.
static int critical_signs(void) {
    int lost = 0;
    for (int j = 1; j <= 4096; ++j) {
        float i = 1.0f + j/2048.0f;
        float n = j % 2 ? nextafterf(i, 0) : 1.0f;
        double r = (double)n/i;
        float c = (float)sqrt(1-r*r);
        c = nextafterf(nextafterf(c, 0), 0);
        for (int k = 0; k < 5; ++k, c = nextafterf(c, 1)) {
            double want = exact_q2(i,n,c);
            float fast = c <= 0.5f ? (n-i)*(n+i)+(i*c)*(i*c) : n*n-i*i*(1-c*c);
            float got = lb_critical_q2(i,n,c,fast);
            lost += (fast > 0) != (want > 0);
            if ((got > 0) != (want > 0) || (got < 0) != (want < 0) ||
                !(fabs(got-want) <= 3e-7*fabs(want))) {
                fprintf(stderr, "critical i=%a n=%a c=%a got %a expected %a\n", i,n,c,got,want);
                return 1;
            }
        }
    }
    printf("20480 critical signs, %d old branch errors\n", lost);
    return lost == 0;
}
#endif

int main(void) {
    if (scale_limits()) return 1;
    if (critical_cutoffs()) return 1;
#if defined(__SIZEOF_INT128__)
    if (integer_limits() || critical_signs()) return 1;
#endif
    if (adjacent_indices()) return 1;
    int failed = check("grazing", lb_airy_c(-1, 1, 0, 1, 0), 1);
    failed |= coupled_guard();
    // Matched terminals. At 2^-14, 1-c*c rounds to one and triggers
    // the old guard. The matched normal wave must survive.
    LbStack empty = {0};
    LbStack scaled_pair = {{1,2},{150,75}};
    for (int rev = 0; rev < 2; ++rev)
        failed |= check("two quarter waves", lb_stack_power(scaled_pair, rev, 1, 1, 0, 1, 600), 9.0f/25.0f);
    failed |= check("tiny modulus", lb_wave_mod(3*0x1p-90f, 4*0x1p-90f), 5*0x1p-90f);
    failed |= check("tiny matched", lb_stack_power(empty, 0, 1, 1, 0, 0x1p-100f, 600), 0);
    failed |= check("rounded exit guard",
                    lb_stack_power(empty, 0, 1, 1, 0, 0x1p-14f, 600), 0);
    failed |= check("matched exit",
                    lb_stack_power(empty, 0, 1, 1, 0, 0x1p-11f, 600), 0);
    failed |= low_index(1.25f);
    failed |= low_index(1.5f);
    // decay_sample checks all three neighboring binary32 results.
    volatile float turn = 0.125f;
    float decay = expf(-4.0f * LB_PI * turn);
    if (!(fabsf(decay - 13950562.0f/67108864.0f) <= 0x1p-26f)) {
        fprintf(stderr, "expf outside certified triplet: %a\n", decay);
        failed = 1;
    }
    // guard_jump proves zero in real arithmetic before rounding the inputs.
    float rounded = (float)(1.0 - 501.0 / 1e9);
    failed |= check("guard input", rounded, 1.0f - 0x1p-21f);
    failed |= check("transparent resonance", lb_airy_c(-rounded, rounded, 0, 1, 0), 0);
    // Same vanishing numerator. Both sides of the historical guard transmit.
    for (int k = 20; k <= 21; ++k) {
        float x = 1.0f - ldexpf(1.0f, -k);
        failed |= check(k == 20 ? "above guard" : "below guard",
                        lb_airy_c(-x, x, 0, 1, 0), 0);
    }
    // 2 * 62.5 / 500 = 1/4 turn. Removing the layer gives bare power 1/5.
    LbStack stack = {{2}, {62.5f}};
    failed |= check("absorbing quarter wave", lb_stack_power(stack, 0, 1, 1, 1, 1, 500),
                    12905551.0f / 33554432.0f);
    stack.d[0] = 0;
    failed |= check("bare substrate", lb_stack_power(stack, 0, 1, 1, 1, 1, 500), 0.2f);
    failed |= check("complex terminal", lb_stack_power(stack, 0, 1, 1, 2, 1, 500), 0.5f);
    // Two quarter waves at 600 nm. Reversing the layers with fixed
    // terminals inverts the squared index ratio from 9/16 to 16/9.
    LbStack pair = {{2, 1.5f}, {75, 100}};
    failed |= check("stack cap", lb_stack_cap(pair, 0.04f), 14930337.0f/67108864.0f);
    LbStack single = {{1.5f}, {100}};
    failed |= check("matched substrate cap", lb_stack_cap(single, 0.04f), 0x1.e4f768p-5f);
    for (int rev = 0; rev <= 1; ++rev) {
        float got = lb_stack_power(pair, rev, 1, 1, 1, 1, 600);
        double want = rev ? 130.0/706 : 305.0/881;
        if (!(fabs(got - want) <= 1e-4)) {
            fprintf(stderr, "two layers rev=%d returned %a, expected %.12g\n", rev, got, want);
            failed = 1;
        }
    }
    return failed;
}
