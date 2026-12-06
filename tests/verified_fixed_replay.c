#include "verified_fixed.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void) {
    char op;size_t count=0,rejected=0;
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    while(scanf(" %c",&op)==1) {
        uint32_t bits=0;unsigned shift=0,valid=0,expected_width=0;
        uint32_t expected_bits=0;
        uint64_t cap=0,al=0,au=0,bl=0,bu=0,lo=0,hi=0;
        if(op=='S') {
            if(scanf("%" SCNu32 " %u %" SCNu64 " %u %" SCNu64 " %" SCNu64,
                &bits,&shift,&cap,&valid,&lo,&hi)!=6)return 2;
        } else if(op=='A') {
            if(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %u %" SCNu64 " %" SCNu64,
                &al,&au,&bl,&bu,&valid,&lo,&hi)!=7)return 2;
        } else if(op=='U') {
            if(scanf("%" SCNu64 " %u %" SCNu32,&cap,&valid,&expected_bits)!=3)return 2;
        } else if(op=='W') {
            if(scanf("%" SCNu64 " %" SCNu64 " %u",&al,&au,&expected_width)!=3)return 2;
        } else return 2;
        for(unsigned m=0;m<4;++m) {
            if(fesetround(modes[m]))return 2;
            feraiseexcept(FE_DIVBYZERO);
            int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
            unsigned csr=_mm_getcsr();
#endif
            MtlxVerifiedFixedBounds a={al,au,1},b={bl,bu,1},out={0,0,0};
            int actual_width=0;uint32_t actual_bits=0;
            if(op=='S')out=mtlx_vf_fixed_scaled(bits,shift,cap);
            else if(op=='A')out=mtlx_vf_fixed_add(a,b);
            else if(op=='U')actual_bits=mtlx_vf_fixed_upper(cap);
            else actual_width=mtlx_vf_fixed_width_accepted(a);
            if((op!='W' && op!='U' && (out.valid!=valid || out.lower!=lo || out.upper!=hi)) ||
               (op=='U' && actual_bits!=expected_bits) ||
               (op=='W' && actual_width!=(int)expected_width) ||
               flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
               || csr!=_mm_getcsr()
#endif
            ) {fprintf(stderr,"fixed mismatch/state leak row %zu (%c)\n",count,op);return 1;}
        }
        ++count;if(op!='W' && !valid)++rejected;
    }
    MtlxVerifiedFixedBounds good={0,1,1},bad={0,1,0};
    if(mtlx_vf_fixed_add(good,bad).valid || mtlx_vf_fixed_width_accepted(bad))return 1;
    bad.valid=2;
    if(mtlx_vf_fixed_add(bad,good).valid || mtlx_vf_fixed_width_accepted(bad))return 1;
    if(!feof(stdin) || count<35000 || rejected<1000)return 2;
    printf("PASS: %zu exact fixed-point rows, %zu rejections; all four rounding modes, flags/MXCSR preserved\n",count,rejected);
    return 0;
}
