#include "verified_normal.h"
#include "verified_normal_float_program.h"
#include "verified_normal_program.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void) {
    if(!mtlx_verified_float_supported())return 77;
    char op;size_t branches=0,points=0,fallbacks=0;
    while(scanf(" %c",&op)==1) {
        uint32_t x=0,expected=0,lo=0,hi=0,alpha=0,eta=0,t=0,lower=0,upper=0,unit_expected=0,raw_power=0;
        if(op=='B') {
            if(scanf("%" SCNu32 " %" SCNu32 " %" SCNu32,&x,&expected,&unit_expected)!=3)return 2;
        } else if(op=='F') {
            if(scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32,
                &t,&alpha,&eta,&raw_power,&unit_expected)!=5)return 2;
        } else if(op=='P') {
            if(scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32,
                &lo,&hi,&alpha,&eta,&t,&expected,&lower,&upper,&raw_power,&unit_expected)!=10)return 2;
        } else return 2;
        (void)lo;(void)hi;(void)lower;(void)upper;
        feraiseexcept(FE_DIVBYZERO);
        int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
        unsigned csr=_mm_getcsr();
#endif
        uint32_t actual;
        if(op=='B') {
            actual=(uint32_t)mtlx_verified_f32_le_zero(x);
            if(mtlx_vf_clamp_unit(x)!=unit_expected)return 1;
            const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
            for(unsigned m=0;m<4;++m) {
                if(fesetround(modes[m]))return 2;
                int before=fetestexcept(FE_ALL_EXCEPT);
                if(mtlx_vf_clamp_unit(x)!=unit_expected || fegetround()!=modes[m] || fetestexcept(FE_ALL_EXCEPT)!=before)return 1;
            }
            if(fesetround(FE_TONEAREST))return 2;
            ++branches;
        }
        else {
            uint32_t env[3]={t,alpha,eta};
            if(mtlx_verified_normal_power_program(env)!=raw_power ||
               mtlx_vf_normal_unit_power_f32(t,alpha,eta)!=unit_expected)return 1;
            if(op=='F') {actual=expected=unit_expected;++fallbacks;}
            else actual=mtlx_vf_normal_density_f32(t,alpha,eta);
            if(op=='P') {
                MtlxVerifiedFloatBounds box[3]={{lo,hi,1},{alpha,alpha,1},{eta,eta,1}};
                MtlxVerifiedFloatBounds interval=mtlx_verified_normal_density(box);
                if(interval.valid!=1 || interval.lower!=lower || interval.upper!=upper)return 1;
                if(actual!=mtlx_verified_normal_f32_program(env))return 1;
                ++points;
            }
        }
        if(actual!=expected || flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
           || csr!=_mm_getcsr()
#endif
        ) {fprintf(stderr,"rounded program mismatch/state leak %c %zu/%zu\n",op,branches,points);return 1;}
    }
    if(!feof(stdin) || branches!=1536 || points<200 || fallbacks!=6)return 2;
    const uint32_t exceptional[]={0x7f800000,0xff800000,0x7fc00000,0xffc00000};
    for(unsigned i=0;i<4;++i) {
        if(mtlx_vf_normal_density_f32(exceptional[i],0x3f800000,0x3f000000)!=0x7fc00000 ||
           mtlx_vf_normal_unit_power_f32(exceptional[i],0x3f800000,0x3f000000)!=0x7fc00000 ||
           mtlx_vf_normal_density_f32(0x3f000000,exceptional[i],0x3f000000)!=0x7fc00000 ||
           mtlx_vf_normal_unit_power_f32(0x3f000000,exceptional[i],0x3f000000)!=0x7fc00000 ||
           mtlx_vf_normal_density_f32(0x3f000000,0x3f800000,exceptional[i])!=0x7fc00000 ||
           mtlx_vf_normal_unit_power_f32(0x3f000000,0x3f800000,exceptional[i])!=0x7fc00000)return 1;
    }
    const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    for(unsigned m=0;m<3;++m) {
        if(fesetround(modes[m]))return 2;
        int flags=fetestexcept(FE_ALL_EXCEPT);
        if(mtlx_vf_normal_density_f32(0x3f000000,0x3f800000,0x3f000000)!=0x7fc00000 ||
           mtlx_vf_normal_unit_power_f32(0x3f000000,0x3f800000,0x3f000000)!=0x7fc00000 ||
           fegetround()!=modes[m] || fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
    }
    if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
    unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);
    if(mtlx_vf_normal_density_f32(0x3f000000,0x3f800000,0x3f000000)!=0x7fc00000 ||
       mtlx_vf_normal_unit_power_f32(0x3f000000,0x3f800000,0x3f000000)!=0x7fc00000 ||
       _mm_getcsr()!=(csr|0x8040u))return 1;
    _mm_setcsr(csr);
#endif
    printf("PASS: %zu IEEE zero/unit projections, %zu rounded density/power executions, %zu exceptional-power cases; FP state/domain rejection checked\n",branches,points,fallbacks);
    return 0;
}
