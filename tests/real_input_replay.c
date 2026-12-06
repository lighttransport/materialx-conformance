#include "verified_float.h"
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static uint32_t convert(uint64_t encoded) {
    double input;memcpy(&input,&encoded,sizeof input);
    fenv_t env;
    if(feholdexcept(&env))return 0x7fc00000;
    volatile double x=input;
    volatile float rounded=(float)x;
    float stored=rounded;uint32_t out;memcpy(&out,&stored,sizeof out);
    if(fesetenv(&env))return 0x7fc00000;
    return out;
}
int main(void) {
#if DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 || DBL_MIN_EXP != -1021
    return 77;
#else
    if(sizeof(double)!=8 || !mtlx_verified_float_supported())return 77;
    uint64_t input;uint32_t expected;size_t count=0;
    while(scanf("%" SCNu64 " %" SCNu32,&input,&expected)==2) {
        feraiseexcept(FE_DIVBYZERO);
        int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
        unsigned csr=_mm_getcsr();
#endif
        uint32_t out=convert(input);
        if(out!=expected || flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
           || csr!=_mm_getcsr()
#endif
        ) {fprintf(stderr,"direct RNE input mismatch/state leak row %zu\n",count);return 1;}
        ++count;
    }
    if(!feof(stdin) || count<8000)return 2;
    printf("PASS: %zu exact direct input-rounding cases; FP state preserved\n",count);
    return 0;
#endif
}
