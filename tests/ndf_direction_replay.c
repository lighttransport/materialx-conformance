#include "verified_direction.h"
#include "verified_float.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static int rejected(MtlxVerifiedNdfDirection d) {
    const uint32_t nan=UINT32_C(0x7fc00000);
    return d.valid==0 && d.x==nan && d.y==nan && d.z==nan && d.cosine==nan;
}
int main(void) {
    if(!mtlx_verified_float_supported())return 77;
    uint32_t alpha,azimuth,radial,rx,ry,rz,x,y,z,cosine;
    size_t count=0,changed=0,boxes=0;char tag;
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    while(scanf(" %c",&tag)==1) {
        if(tag=='B') {
            uint32_t lo,hi,ol,oh;
            if(scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32,&lo,&hi,&ol,&oh)!=4)return 2;
            for(unsigned m=0;m<4;++m) {
                if(fesetround(modes[m]))return 2;
                feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
                const int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
                const unsigned csr=_mm_getcsr();
#endif
                const MtlxVerifiedFloatBounds input={lo,hi,1};
                MtlxVerifiedFloatBounds out=mtlx_vf_ndf_direction_cos_box(input);
                if((m==0 ? (out.valid!=1 || out.lower!=ol || out.upper!=oh) :
                    (out.valid!=0 || out.lower!=UINT32_C(0x7fc00000) || out.upper!=UINT32_C(0x7fc00000))) ||
                    flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
                    || csr!=_mm_getcsr()
#endif
                ) {fprintf(stderr,"cosine box mismatch/state leak %zu mode %u\n",boxes,m);return 1;}
            }
            ++boxes;continue;
        }
        if(tag!='D' || scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32
                " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32,
                &alpha,&azimuth,&radial,&rx,&ry,&rz,&x,&y,&z,&cosine)!=10)return 2;
        for(unsigned m=0;m<4;++m) {
            if(fesetround(modes[m]))return 2;
            feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
            const int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
            const unsigned csr=_mm_getcsr();
#endif
            MtlxVerifiedNdfDirection out=mtlx_vf_ndf24_half(alpha,azimuth,radial);
            if((m==0 ? (out.valid!=1 || out.x!=x || out.y!=y || out.z!=z || out.cosine!=cosine) : !rejected(out)) ||
               flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
               || csr!=_mm_getcsr()
#endif
            ) {fprintf(stderr,"NDF direction mismatch/state leak row %zu mode %u\n",count,m);return 1;}
        }
        changed+=(rx!=x || ry!=y || rz!=z);++count;
    }
    if(!feof(stdin) || count!=1024 || boxes!=15 || changed<10)return 2;
    if(fesetround(FE_TONEAREST))return 2;
    const uint32_t invalid[]={0,UINT32_C(0x80000000),UINT32_C(0xbf000000),UINT32_C(0x3f800001),
        UINT32_C(0x7f800000),UINT32_C(0x7fc00000)};
    for(size_t i=0;i<sizeof(invalid)/sizeof(invalid[0]);++i)
        if(!rejected(mtlx_vf_ndf24_half(invalid[i],0,0)))return 1;
#if defined(__SSE__)
    const unsigned previous=_mm_getcsr();
    _mm_setcsr(previous|UINT32_C(0x8040));
    const unsigned unsupported=_mm_getcsr();
    MtlxVerifiedNdfDirection out=mtlx_vf_ndf24_half(UINT32_C(0x3f000000),0,0);
    if(!rejected(out) || _mm_getcsr()!=unsupported)return 1;
    _mm_setcsr(previous);
#endif
    printf("PASS: %zu strict local NDF directions, %zu normalized changes, %zu cosine boxes; FP state, non-RNE/FTZ and invalid-alpha rejection\n",count,changed,boxes);
    return 0;
}
