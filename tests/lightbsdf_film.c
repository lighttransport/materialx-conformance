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

int main(void) {
    int failed = check("grazing", lb_airy_c(-1, 1, 0, 1, 0), 1);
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
    return failed;
}
