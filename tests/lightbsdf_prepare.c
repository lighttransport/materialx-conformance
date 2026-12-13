// Strict binary32 replay of Check/LightBsdfPrepare.lean. Compile with -ffp-contract=off.
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
               FLT_MAX_EXP == 128 && FLT_EVAL_METHOD == 0, "requires binary32 arithmetic");

static float decode(uint32_t bits) {
    float value;
    memcpy(&value, &bits, sizeof value);
    return value;
}

static float clamp01(float x) { return fmaxf(0, fminf(1, x)); }

// The roughness word doubles as the specular weight.
static void evaluate(float r, float n, float x, float y, float z, float out[5]) {
    float c = clamp01(r);
    float ior = fmaxf(1.05f, fminf(3, n));
    float q = (ior - 1) / (ior + 1);
    float len = sqrtf((x*x + y*y) + z*z);
    out[0] = fmaxf(c*c, 1.f/64);
    out[1] = ior;
    out[2] = 1 / ior;
    out[3] = c * (q*q);
    out[4] = z / len;
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return 2;
    unsigned rows = 0;
    uint32_t words[10];
    while (scanf("%" SCNu32, &words[0]) == 1) {
        for (int i = 1; i < 10; ++i)
            if (scanf("%" SCNu32, &words[i]) != 1) return 2;
        float out[5];
        evaluate(decode(words[0]), decode(words[1]), decode(words[2]), decode(words[3]),
                 decode(words[4]), out);
        ++rows;
        for (int i = 0; i < 5; ++i) {
            uint32_t bits;
            memcpy(&bits, &out[i], sizeof bits);
            if (bits != words[5+i]) {
                fprintf(stderr, "row %u output %d got %08" PRIx32 " expected %08" PRIx32 "\n",
                        rows, i, bits, words[5+i]);
                return 1;
            }
        }
    }
    if (!feof(stdin) || ferror(stdin) || rows != 384) return 2;
    printf("%u rows, %u bitwise matches\n", rows, 5*rows);
    return 0;
}
