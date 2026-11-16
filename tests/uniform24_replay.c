#include "verified_normal.h"
#include "verified_float.h"
#include "vecmath.h"
#include <stdio.h>
#include <inttypes.h>
#include <string.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static uint32_t bits(float x) {uint32_t out;memcpy(&out,&x,sizeof(out));return out;}
static uint32_t original_word_map(uint32_t word) {
    volatile uint32_t index=word>>8;
    volatile float integer=(float)index;
    volatile float result=integer*(1.0f/16777216.0f);
    return bits(result);
}
int main(void) {
    if(!mtlx_verified_float_supported())return 77;
    uint32_t word,expected;size_t count=0;
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    while(scanf("%" SCNu32 " %" SCNu32,&word,&expected)==2) {
        for(unsigned m=0;m<4;++m) {
            if(fesetround(modes[m]))return 2;
            feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
            const int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
            const unsigned csr=_mm_getcsr();
#endif
            if(mtlx_vf_pcg_uniform_bits(word)!=expected || original_word_map(word)!=expected ||
               flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
               || csr!=_mm_getcsr()
#endif
            ) {fprintf(stderr,"uniform24 mismatch/state leak at %zu mode %u\n",count,m);return 1;}
        }
        ++count;
    }
    if(!feof(stdin) || count!=8356)return 2;
    if(fesetround(FE_TONEAREST))return 2;
    for(uint32_t index=0;index<UINT32_C(16777216);++index) {
        word=(index<<8)|(index&255u);
        if(mtlx_vf_pcg_uniform_bits(word)!=original_word_map(word)) {
            fprintf(stderr,"exhaustive uniform24 mismatch at %" PRIu32 "\n",index);return 1;
        }
    }
    pcg32 state;pcg32_seed(&state,UINT64_C(0x5eedc0decafef00d),UINT64_C(0x123456789));
    for(unsigned i=0;i<4096;++i) {
        pcg32 copy=state;
        word=pcg32_next(&copy);
        float sample=pcg32_f(&state);
        if(bits(sample)!=mtlx_vf_pcg_uniform_bits(word) || state.state!=copy.state || state.inc!=copy.inc)return 1;
    }
    printf("PASS: %zu Lean words/all modes/FP state, all 16777216 grid values and 4096 original PCG steps\n",count);
    return 0;
}
