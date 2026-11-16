#include "verified_normal.h"
#include "verified_float.h"
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static int output(unsigned depth) {
    MtlxVerifiedNormalAlbedo out=mtlx_vf_normal_albedo(0x3f800000,0x3f000000,depth);
    printf("%u %u %u %" PRIu64 " %" PRIu64 " %u %" PRIu32 "\n",out.cells,out.fallback_cells,
        out.bounds.valid,out.bounds.lower,out.bounds.upper,out.certified,out.upper_bits);
    return out.bounds.valid==1?0:1;
}
int main(int argc,char **argv) {
    if(!mtlx_verified_float_supported())return 77;
    if(argc==2)return output((unsigned)strtoul(argv[1],0,10));
    char op;size_t cells=0,partitions=0,fallbacks=0;
    while(scanf(" %c",&op)==1) {
        uint32_t alpha,eta,index=0;unsigned depth,expected=0;
        uint64_t lower,upper;
        if(op=='C') {
            if(scanf("%" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu64 " %" SCNu64 " %u",
                &alpha,&eta,&depth,&index,&lower,&upper,&expected)!=7)return 2;
        } else if(op=='P') {
            if(scanf("%" SCNu32 " %" SCNu32 " %u %" SCNu64 " %" SCNu64 " %u",
                &alpha,&eta,&depth,&lower,&upper,&expected)!=6)return 2;
        } else return 2;
        feraiseexcept(FE_DIVBYZERO);
        int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
        unsigned csr=_mm_getcsr();
#endif
        MtlxVerifiedFixedBounds bounds;unsigned actual;
        if(op=='C') {
            MtlxVerifiedNormalCell out=mtlx_vf_normal_cell(alpha,eta,depth,index);
            bounds=out.bounds;actual=out.fallback;++cells;fallbacks+=actual;
        } else {
            MtlxVerifiedNormalAlbedo out=mtlx_vf_normal_albedo(alpha,eta,depth);
            if(out.cells!=(UINT32_C(1)<<depth) || out.upper_bits!=mtlx_vf_fixed_upper(out.bounds.upper))return 1;
            bounds=out.bounds;actual=out.certified;++partitions;
        }
        if(bounds.valid!=1 || bounds.lower!=lower || bounds.upper!=upper || actual!=expected ||
           flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
           || csr!=_mm_getcsr()
#endif
        ) {fprintf(stderr,"fixed normal mismatch/state leak %c row %zu/%zu\n",op,cells,partitions);return 1;}
    }
    if(!feof(stdin) || cells<200 || partitions!=27 || fallbacks==0)return 2;
    const uint32_t invalid[][3]={
        {0,0x3f000000,0},{0x80000000,0x3f000000,0},{0xbf800000,0x3f000000,0},
        {0x3f800001,0x3f000000,0},{0x7f800000,0x3f000000,0},{0x7fc00000,0x3f000000,0},
        {0x3f800000,0,0},{0x3f800000,0x80000000,0},{0x3f800000,0xbf800000,0},
        {0x3f800000,0x7f800000,0},{0x3f800000,0x7fc00000,0},
        {0x3f800000,0x3f000000,24},{0x3f800000,0x3f000000,32},
        {0x3f800000,0x3f000000,UINT32_MAX}};
    for(size_t i=0;i<sizeof(invalid)/sizeof(invalid[0]);++i) {
        MtlxVerifiedNormalAlbedo out=mtlx_vf_normal_albedo(invalid[i][0],invalid[i][1],invalid[i][2]);
        MtlxVerifiedNormalCell cell=mtlx_vf_normal_cell(invalid[i][0],invalid[i][1],invalid[i][2],0);
        if(out.bounds.valid || out.certified || out.cells || cell.bounds.valid || out.upper_bits!=UINT32_C(0x7fc00000))return 1;
    }
    for(unsigned d=0;d<=23;++d) {
        if(mtlx_vf_normal_cell(0x3f800000,0x3f000000,d,UINT32_C(1)<<d).bounds.valid ||
           mtlx_vf_normal_cell(0x3f800000,0x3f000000,d,UINT32_MAX).bounds.valid)return 1;
    }
    const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    for(unsigned m=0;m<3;++m) {
        if(fesetround(modes[m]))return 2;
        int flags=fetestexcept(FE_ALL_EXCEPT);
        if(mtlx_vf_normal_albedo(0x3f800000,0x3f000000,0).bounds.valid ||
           mtlx_vf_normal_cell(0x3f800000,0x3f000000,0,0).bounds.valid ||
           fegetround()!=modes[m] || fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
    }
    if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
    unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);
    if(mtlx_vf_normal_albedo(0x3f800000,0x3f000000,0).bounds.valid ||
       _mm_getcsr()!=(csr|0x8040u))return 1;
    _mm_setcsr(csr);
#endif
    printf("PASS: %zu fixed cells (%zu fallback), %zu exact partitions; domain/FP rejection and state preservation\n",
        cells,fallbacks,partitions);
    return 0;
}
