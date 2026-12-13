// Strict binary32 replay of Check/LightBsdfLayers.lean. Compile with -ffp-contract=off.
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

// The product of two binary32 values is exact in binary64.
static float down_mul(float a, float b) {
    double exact = (double)a * b;
    float r = (float)exact;
    if ((double)r > exact) r = nextafterf(r, -INFINITY);
    return fmaxf(0, r);
}

static float up_mul(float a, float b) {
    double exact = (double)a * b;
    float r = (float)exact;
    if ((double)r < exact) r = nextafterf(r, INFINITY);
    return fminf(1, r);
}

// 1 - x for x in [0,1]; FastTwoSum gives the exact residual.
static float down_compl(float x) {
    float s = 1 - x;
    float residual = (1 - s) - x;
    return fmaxf(0, residual < 0 ? nextafterf(s, -INFINITY) : s);
}

static float up_compl(float x) {
    float s = 1 - x;
    float residual = (1 - s) - x;
    return fminf(1, residual > 0 ? nextafterf(s, INFINITY) : s);
}

// in: coat weight, coat color, metalness, transmission, subsurface, uc, us, uw
static void evaluate(const float in[8], float out[8]) {
    float w = clamp01(in[0]);
    float tint = down_compl(up_mul(w, up_compl(clamp01(in[1]))));
    float T = down_mul(tint, down_compl(up_mul(w, in[5])));
    float m = clamp01(in[2]), t = clamp01(in[3]), s = clamp01(in[4]);
    float dielectric = down_mul(T, down_compl(m));
    float spec = down_mul(dielectric, down_compl(t));
    float pass = down_mul(spec, down_compl(in[6]));
    float glass = down_mul(dielectric, t);
    float metal = down_mul(T, m);
    out[0] = w;
    out[1] = spec;
    out[2] = down_mul(pass, down_compl(s));
    out[3] = down_mul(pass, s);
    out[4] = glass;
    out[5] = down_mul(glass, down_compl(in[7]));
    out[6] = metal;
    out[7] = down_mul(metal, down_compl(in[7]));
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return 2;
    unsigned rows = 0;
    uint32_t words[16];
    while (scanf("%" SCNu32, &words[0]) == 1) {
        for (int i = 1; i < 16; ++i)
            if (scanf("%" SCNu32, &words[i]) != 1) return 2;
        float in[8], out[8];
        for (int i = 0; i < 8; ++i) in[i] = decode(words[i]);
        evaluate(in, out);
        ++rows;
        for (int i = 0; i < 8; ++i) {
            uint32_t bits;
            memcpy(&bits, &out[i], sizeof bits);
            if (bits != words[8+i]) {
                fprintf(stderr, "row %u output %d got %08" PRIx32 " expected %08" PRIx32 "\n",
                        rows, i, bits, words[8+i]);
                return 1;
            }
        }
    }
    if (!feof(stdin) || ferror(stdin) || rows != 512) return 2;
    printf("%u rows, %u bitwise matches\n", rows, 8*rows);
    return 0;
}
