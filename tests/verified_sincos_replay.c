#include "verified_math.h"
#include "verified_float.h"
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <mpfr.h>
#include <stdio.h>
#include <string.h>

static mpfr_t argument, sine, cosine;
static double worst_error;
static uint32_t worst_input;
static size_t accuracy_count;

static float as_float(uint32_t bits) {
    float f; memcpy(&f,&bits,sizeof(f)); return f;
}
static int accuracy(uint32_t input, const MtlxVerifiedSinCos *out) {
    if ((input&UINT32_C(0x7fffffff))>=UINT32_C(0x7f800000)) return 1;
    mpfr_set_flt(argument,as_float(input),MPFR_RNDN);
    mpfr_sin_cos(sine,cosine,argument,MPFR_RNDN);
    double se=fabs((double)as_float(out->sin_bits)-mpfr_get_d(sine,MPFR_RNDN));
    double ce=fabs((double)as_float(out->cos_bits)-mpfr_get_d(cosine,MPFR_RNDN));
    double error=fmax(se,ce);
    if (!isfinite(se) || !isfinite(ce) || error>ldexp(1.,-20)) {
        fprintf(stderr,"sin/cos absolute error at %08" PRIx32 ": %.12g %.12g\n",input,se,ce);
        return 0;
    }
    if (error>worst_error) { worst_error=error; worst_input=input; }
    ++accuracy_count;
    return 1;
}

int main(void) {
    if (!mtlx_verified_float_supported()) return 77;
    mpfr_init2(argument,256); mpfr_init2(sine,256); mpfr_init2(cosine,256);
    uint32_t input, expected_sine, expected_cosine;
    unsigned invalid;
    size_t count=0;
    while (scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %u",&input,&expected_sine,&expected_cosine,&invalid)==4) {
        MtlxVerifiedSinCos out;
        feraiseexcept(FE_DIVBYZERO);
        int before=fetestexcept(FE_ALL_EXCEPT);
        if (!mtlx_verified_sincos(input,&out) || out.sin_bits!=expected_sine ||
            out.cos_bits!=expected_cosine || out.invalid!=invalid || before!=fetestexcept(FE_ALL_EXCEPT)) {
            fprintf(stderr,"sincos model mismatch row %zu input=%08" PRIx32
                " expected=%08" PRIx32 ",%08" PRIx32 "/%u actual=%08" PRIx32 ",%08" PRIx32 "/%u\n",
                count,input,expected_sine,expected_cosine,invalid,out.sin_bits,out.cos_bits,out.invalid);
            return 1;
        }
        if (!accuracy(input,&out)) return 1;
        ++count;
    }
    if (!feof(stdin) || count<8000) return 2;
    uint32_t seed=UINT32_C(0x9e3779b9);
    for (unsigned i=0;i<65536;++i) {
        seed=UINT32_C(1664525)*seed+UINT32_C(1013904223);
        MtlxVerifiedSinCos out;
        if (!mtlx_verified_sincos(seed,&out) || !accuracy(seed,&out)) return 1;
    }
    mpfr_clear(argument); mpfr_clear(sine); mpfr_clear(cosine);
    printf("PASS: %zu bit-exact sin/cos model cases; %zu MPFR-256 checks; max absolute error %.12g at %08" PRIx32 "\n",
        count,accuracy_count,worst_error,worst_input);
    return 0;
}
