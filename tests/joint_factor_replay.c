#include "verified_normal.h"
#include "verified_float.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static int factory(void) {
    MtlxVerifiedNormalAlbedo certificate=mtlx_vf_normal_albedo(0x3f800000,0x3f000000,15);
    if(!certificate.certified || certificate.cells!=32768 ||
       certificate.bounds.lower!=UINT64_C(231868948319970) ||
       certificate.bounds.upper!=UINT64_C(231923771667225) ||
       certificate.upper_bits!=UINT32_C(0x3f52eef7))return 1;
    const uint32_t reserves[]={0,0x80000000,MTLX_VF_POWER_SCALE_RESERVE_BITS,0x3c23d70a,0x3f000000,0x3f7fffff};
    for(unsigned i=0;i<sizeof(reserves)/sizeof(reserves[0]);++i) {
        MtlxVerifiedFloatBounds factor=mtlx_vf_normal_factor(certificate,reserves[i]);
        if(factor.valid!=1)return 1;
        printf("%" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32 "\n",
            certificate.upper_bits,reserves[i],factor.lower,factor.upper);
    }
    MtlxVerifiedNormalAlbedo bad=certificate;
#define REJECT_CHANGE(field,value) do {bad=certificate;bad.field=(value);if(mtlx_vf_normal_factor(bad,0).valid)return 1;} while(0)
    REJECT_CHANGE(certified,0);REJECT_CHANGE(certified,2);REJECT_CHANGE(cells,0);
    REJECT_CHANGE(bounds.valid,0);REJECT_CHANGE(bounds.valid,2);
    REJECT_CHANGE(bounds.upper,MTLX_VERIFIED_FIXED_SCALE+1);
    REJECT_CHANGE(bounds.lower,bad.bounds.upper+1);
    REJECT_CHANGE(upper_bits,certificate.upper_bits+1);
    REJECT_CHANGE(bounds.lower,0);
#undef REJECT_CHANGE
    bad=mtlx_vf_normal_albedo(0x3f800000,0x3f000000,0);
    if(bad.certified || !bad.bounds.valid || mtlx_vf_normal_factor(bad,0).valid)return 1;
    return 0;
}
int main(int argc,char **argv) {
    (void)argv;
    if(!mtlx_verified_float_supported())return 77;
    if(argc==2)return factory();
    uint32_t upper,reserve,lower,higher;unsigned valid;size_t cases=0,accepted=0;
    while(scanf("%" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu32,
        &upper,&reserve,&valid,&lower,&higher)==5) {
        feraiseexcept(FE_DIVBYZERO);
        int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
        unsigned csr=_mm_getcsr();
#endif
        MtlxVerifiedFloatBounds out=mtlx_vf_joint_factor(upper,reserve);
        if(out.valid!=valid || out.lower!=lower || out.upper!=higher ||
           flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
           || csr!=_mm_getcsr()
#endif
        ) {fprintf(stderr,"joint factor mismatch/state leak %zu\n",cases);return 1;}
        ++cases;accepted+=valid;
    }
    if(!feof(stdin) || cases<2500 || accepted<500 || accepted==cases)return 2;
    const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    for(unsigned m=0;m<3;++m) {
        if(fesetround(modes[m]))return 2;
        int flags=fetestexcept(FE_ALL_EXCEPT);
        if(mtlx_vf_joint_factor(0x3f800000,0).valid || fegetround()!=modes[m] ||
           fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
    }
    if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
    unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);
    if(mtlx_vf_joint_factor(0x3f800000,0).valid || _mm_getcsr()!=(csr|0x8040u))return 1;
    _mm_setcsr(csr);
#endif
    printf("PASS: %zu shared factor rows, %zu accepted; FP/domain rejection and state preservation\n",cases,accepted);
    return 0;
}
