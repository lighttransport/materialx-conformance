// Replay LightBsdfFilmGrazing and LightBsdfFilmStack32 against LightRT.
// Compile with -ffp-contract=off -fno-fast-math and the mtlxrender include path.
#include "lightbsdf.h"
#include <float.h>
#include <stdio.h>

_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && FLT_MAX_EXP == 128 &&
               FLT_EVAL_METHOD == 0, "requires binary32 arithmetic");

static int check(const char *name, float got, float want) {
    if (got == want) return 0;
    fprintf(stderr, "%s returned %a, expected %a\n", name, got, want);
    return 1;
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

int main(void) {
    int failed = check("grazing", lb_airy_c(-1, 1, 0, 1, 0), 1);
    failed |= coupled_guard();
    // guard_jump proves zero in real arithmetic before rounding the inputs.
    float rounded = (float)(1.0 - 501.0 / 1e9);
    failed |= check("guard input", rounded, 1.0f - 0x1p-21f);
    failed |= check("guard jump", lb_airy_c(-rounded, rounded, 0, 1, 0), 1);
    // Same vanishing numerator. Only the smaller denominator trips the guard.
    for (int k = 20; k <= 21; ++k) {
        float x = 1.0f - ldexpf(1.0f, -k);
        failed |= check(k == 20 ? "above guard" : "below guard",
                        lb_airy_c(-x, x, 0, 1, 0), k == 20 ? 0 : 1);
    }
    // 2 * 62.5 / 500 = 1/4 turn. Removing the layer gives bare power 1/5.
    LbStack stack = {{2}, {62.5f}};
    failed |= check("absorbing quarter wave", lb_stack_power(stack, 0, 1, 1, 1, 1, 500),
                    12905551.0f / 33554432.0f);
    stack.d[0] = 0;
    failed |= check("bare substrate", lb_stack_power(stack, 0, 1, 1, 1, 1, 500), 0.2f);
    // Two quarter waves at 600 nm. Reversing the layers with fixed
    // terminals inverts the squared index ratio from 9/16 to 16/9.
    LbStack pair = {{2, 1.5f}, {75, 100}};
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
