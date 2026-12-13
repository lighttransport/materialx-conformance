// Strict binary32 replay of Check/LightBsdfBinary32.lean. Compile with -ffp-contract=off.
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

static float corrected(float x, float reserve) {
    // FastTwoSum recovers the sign of the residual even for widely separated inputs.
    float large = fmaxf(x, reserve);
    float small = fminf(x, reserve);
    float sum = large + small;
    float residual = small - (sum - large);
    return fminf(1, residual > 0 ? nextafterf(sum, INFINITY) : sum);
}

static void evaluate(float a, float f, float m, float out[4]) {
    float t = fmaxf(0, a - .28f);
    float view = m / (m + .62f);
    float rough = (t*t) / (t + .075f);
    float white = 1 - 1.13f * view * rough;
    float o = 1 - m;
    float o2 = o*o;
    float poly = .017f + .044f*o + .122f*o2;
    float scale = .74f*a + 7.7f*a*a;
    float black = poly + (1.16f*o2*o2*o) / (1 + scale/(m + .087f));
    float ramp = fmaxf(0, fminf(1, 2 - 64*m));
    out[0] = fminf(1, fmaxf(ramp, white));
    out[1] = fminf(1, fmaxf(ramp, f*white + (1-f)*black));
    int valid = a >= 1.f/64 && a <= 1 && m >= 1.f/64 && m <= 1;
    out[2] = valid ? corrected(out[0], 0x1p-15f) : 1;
    out[3] = valid && f >= 0 && f <= 1 ? corrected(out[1], 0x1p-6f) : 1;
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return 2;
    unsigned rows = 0;
    uint32_t words[7];
    while (scanf("%" SCNu32, &words[0]) == 1) {
        for (int i = 1; i < 7; ++i)
            if (scanf("%" SCNu32, &words[i]) != 1) return 2;
        float out[4];
        evaluate(decode(words[0]), decode(words[1]), decode(words[2]), out);
        ++rows;
        for (int i = 0; i < 4; ++i) {
            uint32_t bits;
            memcpy(&bits, &out[i], sizeof bits);
            if (bits != words[3+i]) {
                fprintf(stderr, "row %u output %d got %08" PRIx32 " expected %08" PRIx32 "\n",
                        rows, i, bits, words[3+i]);
                return 1;
            }
        }
    }
    if (!feof(stdin) || ferror(stdin) || rows != 240) return 2;
    printf("%u rows, %u bitwise matches\n", rows, 4*rows);
    return 0;
}
