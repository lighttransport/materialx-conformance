#include "verified_normal.h"
#include "verified_float.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void) {
    if(!mtlx_verified_float_supported())return 77;
    uint32_t a,e,i,lo,hi;unsigned d,fb;
    uint64_t lower,upper;
    size_t count=0,unresolved=0,widened=0;
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    while(scanf("%" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu32 " %" SCNu32
                " %" SCNu64 " %" SCNu64 " %u",&a,&e,&d,&i,&lo,&hi,&lower,&upper,&fb)==9) {
        const uint64_t cap=(UINT64_C(2)*i+1)<<(48u-2u*d);
        if(lower>upper || upper>cap)return 2;
        for(unsigned m=0;m<4;++m) {
            if(fesetround(modes[m]))return 2;
            feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
            const int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
            const unsigned csr=_mm_getcsr();
#endif
            MtlxVerifiedNormalCell out=mtlx_vf_normal_cell_expanded(a,e,d,i,lo,hi);
            if((m==0 ? (out.bounds.valid!=1 || out.bounds.lower!=lower || out.bounds.upper!=upper || out.fallback!=fb) : out.bounds.valid!=0) ||
               flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
               || csr!=_mm_getcsr()
#endif
            ) {fprintf(stderr,"expanded cell mismatch/state leak at %zu mode %u\n",count,m);return 1;}
        }
        if(fesetround(FE_TONEAREST))return 2;
        MtlxVerifiedNormalCell original=mtlx_vf_normal_cell(a,e,d,i);
        if(original.bounds.valid!=1 || lower>original.bounds.lower || upper<original.bounds.upper) {
            fprintf(stderr,"expanded enclosure lost original cell at %zu\n",count);return 1;
        }
        widened+=(lower<original.bounds.lower || original.bounds.upper<upper);
        unresolved+=fb;++count;
    }
    if(!feof(stdin) || count!=720 || !widened || !unresolved)return 2;
    const uint32_t one=UINT32_C(0x3f800000),half=UINT32_C(0x3f000000);
    const unsigned depths[]={0,24,32};
    for(unsigned k=0;k<3;++k)
        if(mtlx_vf_normal_cell_expanded(one,half,depths[k],1,0,one).bounds.valid)return 1;
    if(mtlx_vf_normal_cell_expanded(one,half,1,0,1,one).bounds.valid ||
       mtlx_vf_normal_cell_expanded(one,half,1,0,0,half-1).bounds.valid ||
       mtlx_vf_normal_cell_expanded(one,half,1,0,0,one+1).bounds.valid ||
       mtlx_vf_normal_cell_expanded(one,half,1,0,UINT32_C(0x80000000),one).bounds.valid ||
       mtlx_vf_normal_cell_expanded(one,half,1,0,0,UINT32_C(0x7fc00000)).bounds.valid)return 1;
    printf("PASS: %zu expanded cells, %zu widened, %zu unresolved; RNE agreement, non-RNE rejection and FP state\n",count,widened,unresolved);
    return 0;
}
