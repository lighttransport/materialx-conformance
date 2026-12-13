// Strict binary32 replay of Check/LightBsdfWeight.lean. Compile with -ffp-contract=off.
// Directed rounding is done from the nearest result and its exact residual, so the
// rounding mode never changes.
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

static float positive(float x) { return x > 0 ? x : 0; }

// `exact` must be the exact value, e.g. a product of two binary32 values.
static float up(double exact) {
    float r = (float)exact;
    return (double)r < exact ? nextafterf(r, INFINITY) : r;
}

static float down(double exact) {
    float r = (float)exact;
    if ((double)r > exact) r = nextafterf(r, -INFINITY);
    return positive(r);
}

// TwoSum: s + residual is the exact sum.
static float two_sum(float a, float b, float *residual) {
    float s = a + b;
    float bb = s - a;
    *residual = (a - (s - bb)) + (b - bb);
    return s;
}

static float up_add(float a, float b) {
    float e, s = two_sum(a, b, &e);
    return e > 0 ? nextafterf(s, INFINITY) : s;
}

static float down_add(float a, float b) {
    float e, s = two_sum(a, b, &e);
    return positive(e < 0 ? nextafterf(s, -INFINITY) : s);
}

static float cap(float c, float x) { return fminf(c, x); }

static float root_sq_up(float alpha, float x, float y, float z) {
    float a = cap(4, up((double)alpha * fabsf(x)));
    float b = cap(4, up((double)alpha * fabsf(y)));
    float ab = cap(32, up_add(cap(16, up((double)a * a)), cap(16, up((double)b * b))));
    return cap(64, up_add(ab, cap(16, up((double)z * z))));
}

static float root_sq_down(float alpha, float x, float y, float z) {
    float a = down((double)alpha * fabsf(x));
    float b = down((double)alpha * fabsf(y));
    float ab = down_add(down((double)a * a), down((double)b * b));
    return down_add(ab, down((double)z * z));
}

static float smith_up(float alpha, float x, float y, float z) {
    float r = sqrtf(root_sq_up(alpha, x, y, z));
    return cap(16, up((double)r * (1.0 + 0x1p-23)));
}

static float smith_down(float alpha, float x, float y, float z) {
    float s = root_sq_down(alpha, x, y, z);
    if (s == 0) return 0;
    return down((double)sqrtf(s) * (1.0 - 0x1p-23));
}

// Largest binary32 value at most n/d, for d > 0. A product of two floats is exact in binary64.
static float down_div(float n, float d) {
    float q = n / d;
    while ((double)q * d > n) q = nextafterf(q, -INFINITY);
    while ((double)nextafterf(q, INFINITY) * d <= n) q = nextafterf(q, INFINITY);
    return positive(q);
}

static float mask_down(float alpha, const float v[3], const float l[3]) {
    float n = down((double)l[2] *
                   down_add(v[2], smith_down(alpha, v[0], v[1], v[2])));
    float p = cap(64, up((double)v[2] * smith_up(alpha, l[0], l[1], l[2])));
    float q = cap(64, up((double)l[2] * smith_up(alpha, v[0], v[1], v[2])));
    return down_div(n, cap(128, up_add(p, q)));
}

static float schlick_down(float f0, float c) {
    float o = down_add(1, -c);
    float o2 = down((double)o * o);
    float o5 = down((double)down((double)o2 * o2) * o);
    return down_add(f0, down((double)down_add(1, -f0) * o5));
}

// in: alpha, f0, c, view xyz, light xyz
static void evaluate(const float in[9], float out[3]) {
    out[0] = schlick_down(in[1], in[2]);
    out[1] = mask_down(in[0], in + 3, in + 6);
    out[2] = down((double)out[0] * out[1]);
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return 2;
    unsigned rows = 0, nonzero = 0;
    uint32_t words[12];
    while (scanf("%" SCNu32, &words[0]) == 1) {
        for (int i = 1; i < 12; ++i)
            if (scanf("%" SCNu32, &words[i]) != 1) return 2;
        float in[9], out[3];
        for (int i = 0; i < 9; ++i) in[i] = decode(words[i]);
        evaluate(in, out);
        ++rows;
        nonzero += out[2] != 0;
        for (int i = 0; i < 3; ++i) {
            uint32_t bits;
            memcpy(&bits, &out[i], sizeof bits);
            if (bits != words[9+i]) {
                fprintf(stderr, "row %u output %d got %08" PRIx32 " expected %08" PRIx32 "\n",
                        rows, i, bits, words[9+i]);
                return 1;
            }
        }
    }
    if (!feof(stdin) || ferror(stdin) || rows != 512) return 2;
    printf("%u rows, %u bitwise matches, %u nonzero weights\n", rows, 3*rows, nonzero);
    return 0;
}
