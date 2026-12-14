// Strict binary32 replay of Check/LightBsdfReflection.lean. Compile with -ffp-contract=off.
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
               FLT_MAX_EXP == 128 && FLT_EVAL_METHOD == 0, "requires binary32 arithmetic");

static float decode(uint32_t bits) {
    float value;
    memcpy(&value, &bits, sizeof value);
    return value;
}

static void reflect(const float v[3], const float h[3], float out[3]) {
    float d = v[0]*h[0] + v[1]*h[1] + v[2]*h[2];
    float twice = d + d;
    for (int i = 0; i < 3; ++i) out[i] = twice*h[i] - v[i];
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return 2;
    unsigned rows = 0;
    uint32_t words[9];
    while (scanf("%" SCNu32, &words[0]) == 1) {
        for (int i = 1; i < 9; ++i)
            if (scanf("%" SCNu32, &words[i]) != 1) return 2;
        float v[3], h[3], out[3];
        for (int i = 0; i < 3; ++i) { v[i] = decode(words[i]); h[i] = decode(words[3+i]); }
        reflect(v, h, out);
        ++rows;
        for (int i = 0; i < 3; ++i) {
            uint32_t bits;
            memcpy(&bits, &out[i], sizeof bits);
            // Lean values are rationals, so a zero carries no sign.
            if (out[i] == 0) bits = 0;
            if (bits != words[6+i]) {
                fprintf(stderr, "row %u output %d got %08" PRIx32 " expected %08" PRIx32 "\n",
                        rows, i, bits, words[6+i]);
                return 1;
            }
        }
    }
    if (!feof(stdin) || ferror(stdin) || rows != 512) return 2;
    printf("%u rows, %u bitwise matches up to the sign of zero\n", rows, 3*rows);
    return 0;
}
