#include "verified_float.h"
#include "verified_normal.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void) {
    if(!mtlx_verified_float_supported())return 77;
    char op;size_t count=0,accepted=0,policies=0;
    while(scanf(" %c",&op)==1) {
        uint32_t factor=0,power=0,expected=0,reserve=0,upper=0,lo=0,hi=0;unsigned valid=0;
        if(op=='R') {
            if(scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32,&reserve,&upper,&lo,&hi)!=4)return 2;
        } else if(op=='S') {
            if(scanf("%" SCNu32 " %" SCNu32 " %u %" SCNu32,&factor,&power,&valid,&expected)!=4)return 2;
        } else return 2;
        feraiseexcept(FE_DIVBYZERO);
        int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
        unsigned csr=_mm_getcsr();
#endif
        if(op=='R') {
            if(reserve!=MTLX_VF_POWER_SCALE_RESERVE_BITS)return 1;
            MtlxVerifiedFloatBounds f=mtlx_vf_joint_factor(upper,reserve);
            if(f.valid!=1 || f.lower!=lo || f.upper!=hi)return 1;
            ++policies;
        } else {
            uint32_t actual=mtlx_vf_scale_unit_power(factor,power);
            if(actual!=expected) {fprintf(stderr,"scale mismatch row %zu\n",count);return 1;}
            ++count;accepted+=valid;
        }
        if(flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
           || csr!=_mm_getcsr()
#endif
        )return 1;
    }
    if(!feof(stdin) || count<4500 || accepted<1000 || accepted==count || policies!=1)return 2;
    const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    for(unsigned i=0;i<3;++i) {
        if(fesetround(modes[i]))return 2;
        int flags=fetestexcept(FE_ALL_EXCEPT);
        if(mtlx_vf_scale_unit_power(0x3f800000,0x3f000000)!=0x7fc00000 ||
           fegetround()!=modes[i] || flags!=fetestexcept(FE_ALL_EXCEPT))return 1;
    }
    if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
    unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);
    if(mtlx_vf_scale_unit_power(0x3f800000,0x3f000000)!=0x7fc00000 ||
       _mm_getcsr()!=(csr|0x8040u))return 1;
    _mm_setcsr(csr);
#endif
    printf("PASS: %zu exact rounded-power scales, %zu accepted; policy constant, factor and FP state checked\n",count,accepted);
    return 0;
}
