#include "verified_float.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif

int main(void) {
    if (!mtlx_verified_float_supported()) {
        fputs("strict IEEE binary32 environment unavailable\n", stderr);
        return 77;
    }
    /* Reject unsupported rounding/denormal modes without altering them. */
    const int rounding_modes[] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    for (unsigned i=0; i<sizeof(rounding_modes)/sizeof(rounding_modes[0]); ++i) {
        if (fesetround(rounding_modes[i])) return 2;
        if (mtlx_verified_float_supported() || fegetround()!=rounding_modes[i]) {
            fputs("unsupported rounding mode accepted or changed\n",stderr);
            return 1;
        }
    }
    if (fesetround(FE_TONEAREST)) return 2;
#if defined(__SSE__)
    unsigned csr = _mm_getcsr();
    const unsigned denormal_modes[] = {0x8000u, 0x40u, 0x8040u};
    for (unsigned i=0; i<sizeof(denormal_modes)/sizeof(denormal_modes[0]); ++i) {
        _mm_setcsr(csr | denormal_modes[i]);
        if (mtlx_verified_float_supported() || _mm_getcsr()!=(csr | denormal_modes[i])) {
            _mm_setcsr(csr);
            fputs("unsupported denormal mode accepted or changed\n",stderr);
            return 1;
        }
    }
    _mm_setcsr(csr);
#endif
    if (!mtlx_verified_float_supported()) return 1;
    char op[16];
    uint32_t x, y, expected;
    unsigned expected_flags;
    size_t count=0;
    while (scanf("%15s %" SCNu32 " %" SCNu32 " %" SCNu32 " %u",op,&x,&y,&expected,&expected_flags)==5) {
        MtlxVerifiedFloatResult out;
        feraiseexcept(FE_DIVBYZERO);
        int before=fetestexcept(FE_ALL_EXCEPT);
        if (!strcmp(op,"add")) out=mtlx_vf_add(x,y);
        else if (!strcmp(op,"sub")) out=mtlx_vf_sub(x,y);
        else if (!strcmp(op,"mul")) out=mtlx_vf_mul(x,y);
        else if (!strcmp(op,"div")) out=mtlx_vf_div(x,y);
        else if (!strcmp(op,"sqrt")) out=mtlx_vf_sqrt(x);
        else return 2;
        if (out.bits!=expected || out.flags!=expected_flags || before!=fetestexcept(FE_ALL_EXCEPT)) {
            fprintf(stderr,"binary32 mismatch row %zu: %s %08" PRIx32 " %08" PRIx32
                " expected %08" PRIx32 "/%u, got %08" PRIx32 "/%u\n",
                count,op,x,y,expected,expected_flags,out.bits,out.flags);
            return 1;
        }
        ++count;
    }
    if (!feof(stdin) || count<50000) return 2;
    printf("PASS: %zu binary32 operation results and exception flags; caller FP flags preserved\n",count);
    return 0;
}
