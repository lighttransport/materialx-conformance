#include "verified_vndf.h"
#include "verified_float.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static int equal_trace(MtlxVerifiedVndfTrace t,unsigned valid,const uint32_t expected[18]) {
    const uint32_t got[18]={t.stretched.x,t.stretched.y,t.stretched.z,t.cap.x,t.cap.y,t.cap.z,
        t.raw.x,t.raw.y,t.raw.z,t.half.x,t.half.y,t.half.z,t.u,t.v,t.phase,t.radial,t.stretched_length,t.raw_length};
    if(t.valid!=valid)return 0;
    for(unsigned i=0;i<18;++i)if(got[i]!=expected[i])return 0;
    return 1;
}
int main(void) {
    if(!mtlx_verified_float_supported())return 77;
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    uint32_t in[7],expected[18],nan[18];unsigned bulk,valid;char tag;size_t count=0;
    for(unsigned i=0;i<18;++i)nan[i]=UINT32_C(0x7fc00000);
    while(scanf(" %c",&tag)==1) {
        if(tag!='V')return 2;
        for(unsigned i=0;i<7;++i)if(scanf("%" SCNu32,&in[i])!=1)return 2;
        if(scanf("%u %u",&bulk,&valid)!=2)return 2;
        for(unsigned i=0;i<18;++i)if(scanf("%" SCNu32,&expected[i])!=1)return 2;
        const MtlxVerifiedBitVec3 view={in[2],in[3],in[4]};
        for(unsigned mode=0;mode<4;++mode) {
            if(fesetround(modes[mode]))return 2;
            feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
            const int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
            const unsigned csr=_mm_getcsr();
#endif
            const MtlxVerifiedVndfTrace out=mtlx_vf_vndf24_trace(in[0],in[1],view,in[5],in[6]);
            if(!equal_trace(out,mode==0?valid:0,mode==0?expected:nan) || flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
                || csr!=_mm_getcsr()
#endif
            ) {fprintf(stderr,"VNDF mismatch/state leak row %zu mode %u\n",count,mode);return 1;}
        }
#if defined(__SSE__)
        if(fesetround(FE_TONEAREST))return 2;
        const unsigned csr=_mm_getcsr();
        _mm_setcsr(csr|0x8040u);
        const unsigned unsupported=_mm_getcsr();
        const MtlxVerifiedVndfTrace flushed=mtlx_vf_vndf24_trace(in[0],in[1],view,in[5],in[6]);
        if(!equal_trace(flushed,0,nan)||unsupported!=_mm_getcsr())return 1;
        _mm_setcsr(csr);
#endif
        (void)bulk;++count;
    }
    if(fesetround(FE_TONEAREST))return 2;
    printf("PASS: %zu exact VNDF traces, rejection and FP state\n",count);
    return 0;
}
