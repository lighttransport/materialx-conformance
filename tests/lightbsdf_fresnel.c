// Strict binary32 replay of Check/LightBsdfFresnel.lean. Compile with -ffp-contract=off.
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

// Largest binary32 value at most n/d, for d > 0. A product of two floats is exact in binary64.
static float down_div(float n, float d) {
    float q = n / d;
    while ((double)q * d > n) q = nextafterf(q, -INFINITY);
    while ((double)nextafterf(q, INFINITY) * d <= n) q = nextafterf(q, INFINITY);
    return positive(q);
}

static float high_of(float cap, double exact) { return fminf(cap, up(exact)); }

// `exact` differences of two binary32 values are formed with TwoSum.
static float low_diff(float a, float b) { return down_add(a, -b); }
static float high_diff(float a, float b) { return up_add(a, -b); }

static float ip_low(float al, float ah, float bl, float bh) {
    float g = fmaxf(low_diff(al, bh), low_diff(bl, ah));
    float s = fminf(64, up_add(ah, bh));
    if (s == 0) return 0;
    float r = down_div(g, s);
    return down((double)r * r);
}

static float ip_high(float al, float ah, float bl, float bh) {
    float d = fminf(64, fmaxf(fmaxf(0, high_diff(ah, bl)), high_diff(bh, al)));
    float s = down_add(al, bl);
    if (s <= d) return 1;
    // d < s, so the quotient is below one; take the smallest binary32 value at least d/s.
    float r = down_div(d, s);
    if ((double)r * s < d) r = nextafterf(r, INFINITY);
    r = fminf(1, r);
    return high_of(1, (double)r * r);
}

static float root_up(float s) {
    return up((double)sqrtf(s) * (1.0 + 0x1p-23));
}

static float root_down(float s) { return down((double)sqrtf(s) * (1.0 - 0x1p-23)); }

// in: eta, c
static void evaluate(const float in[2], float out[3]) {
    float eta = in[0], c = in[1];
    float sin_high = fminf(1, up_add(1, -down((double)c * c)));
    float sin_low = down_add(1, -high_of(1, (double)c * c));
    float ee_high = high_of(16, (double)eta * eta);
    float snell_low = down_add(1, -high_of(16, (double)ee_high * sin_high));
    float ee_sin = down((double)down((double)eta * eta) * sin_low);
    float snell_high = fminf(1, positive(up_add(1, -ee_sin)));
    float t_low = snell_low == 0 ? 0 : root_down(snell_low);
    float t_high = snell_high == 0 ? 0 : fminf(1, root_up(snell_high));
    float ec_low = down((double)eta * c), ec_high = high_of(4, (double)eta * c);
    float et_low = down((double)eta * t_low), et_high = high_of(4, (double)eta * t_high);
    float p = ip_low(ec_low, ec_high, t_low, t_high);
    float q = ip_low(c, c, et_low, et_high);
    float sum = down_add(p, q);
    out[0] = down((double)sum / 2);
    p = ip_high(ec_low, ec_high, t_low, t_high);
    q = ip_high(c, c, et_low, et_high);
    out[1] = c == 0 ? 1 : high_of(1, (double)fminf(2, up_add(p, q)) / 2);
    out[2] = down_add(1, -out[1]);
}

int main(void) {
    if (fegetround() != FE_TONEAREST) return 2;
    unsigned rows = 0;
    uint32_t words[5];
    while (scanf("%" SCNu32, &words[0]) == 1) {
        for (int i = 1; i < 5; ++i)
            if (scanf("%" SCNu32, &words[i]) != 1) return 2;
        float in[2] = {decode(words[0]), decode(words[1])}, out[3];
        evaluate(in, out);
        ++rows;
        for (int i = 0; i < 3; ++i) {
            uint32_t bits;
            memcpy(&bits, &out[i], sizeof bits);
            if (bits != words[2+i]) {
                fprintf(stderr, "row %u output %d got %08" PRIx32 " expected %08" PRIx32 "\n",
                        rows, i, bits, words[2+i]);
                return 1;
            }
        }
    }
    if (!feof(stdin) || ferror(stdin) || rows != 99) return 2;
    printf("%u rows, %u bitwise matches\n", rows, 3*rows);
    return 0;
}
