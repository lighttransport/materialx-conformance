#include "verified_normal.h"
#include "verified_float.h"
#include "verified_ndf_power_program.h"
#include "verified_ndf_density_program.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#include <stdlib.h>
#include <string.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif

#ifdef NDF_GRID24
#define sample_albedo mtlx_vf_ndf24_sample_albedo
#define sample_cell mtlx_vf_ndf24_sample_cell
#else
#define sample_albedo mtlx_vf_ndf_sample_albedo
#define sample_cell mtlx_vf_ndf_sample_cell
#endif

static MtlxVerifiedFloatBounds cosine_range(uint32_t alpha,uint32_t lo,uint32_t hi) {
    MtlxVerifiedFloatBounds one=mtlx_vf_range_point(UINT32_C(0x3f800000));
    MtlxVerifiedFloatBounds a=mtlx_vf_range_point(alpha),u={lo,hi,1};
    MtlxVerifiedFloatBounds numerator=mtlx_vf_range_sub(one,u);
    MtlxVerifiedFloatBounds slope=mtlx_vf_range_sub(mtlx_vf_range_mul(a,a),one);
    MtlxVerifiedFloatBounds denominator=mtlx_vf_range_add(one,mtlx_vf_range_mul(slope,u));
    return mtlx_vf_range_sqrt(mtlx_vf_range_div(numerator,denominator));
}

int main(int argc,char **argv) {
    if(!mtlx_verified_float_supported())return 77;
    if(argc==3 && strcmp(argv[1],"--certificate")==0) {
        unsigned depth=(unsigned)strtoul(argv[2],0,10);
        feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
        const int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
        const unsigned csr=_mm_getcsr();
#endif
        MtlxVerifiedNormalAlbedo out=sample_albedo(UINT32_C(0x3f800000),UINT32_C(0x3f000000),depth);
        if(!out.bounds.valid || flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
            || csr!=_mm_getcsr()
#endif
        )return 1;
        printf("N %" PRIu32 " %" PRIu64 " %" PRIu64 " %u\n",out.cells,out.bounds.lower,out.bounds.upper,out.certified);
        return 0;
    }
    if(argc!=1)return 2;
    char tag;size_t points=0,cells=0,accepted=0,exceptional=0,stage_fail=0,density_fail=0;
    const int modes[]={FE_TONEAREST,FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    while(scanf(" %c",&tag)==1) {
        if(tag=='P') {
            uint32_t a,e,u,c,p,unit,lo,hi;unsigned valid;
            if(scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32
                     " %" SCNu32 " %u %" SCNu32 " %" SCNu32,&a,&e,&u,&c,&p,&unit,&valid,&lo,&hi)!=9)return 2;
#ifdef NDF_GRID24
            const uint32_t word=u;u=mtlx_vf_pcg_uniform_bits(word);
#endif
            for(unsigned m=0;m<4;++m) {
                if(fesetround(modes[m]))return 2;
                feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
                const int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
                const unsigned csr=_mm_getcsr();
#endif
                uint32_t nc=mtlx_vf_ggx_ndf_cos(a,u);
#ifdef NDF_GRID24
                uint32_t np=mtlx_vf_ndf24_sample_unit_power(a,e,word);
#else
                uint32_t np=mtlx_vf_ndf_sample_unit_power(a,e,u);
#endif
                if(nc!=(m?UINT32_C(0x7fc00000):c) || np!=(m?UINT32_C(0x7fc00000):unit) ||
                   flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
                   || csr!=_mm_getcsr()
#endif
                ) {fprintf(stderr,"NDF point mismatch/state leak %zu mode %u\n",points,m);return 1;}
            }
            if(fesetround(FE_TONEAREST))return 2;
            uint32_t env[4]={0,a,e,c};
            if(mtlx_verified_sampled_cos_power(env)!=p)return 1;
            MtlxVerifiedFloatBounds r=cosine_range(a,u,u);
            if(r.valid!=valid || r.lower!=lo || r.upper!=hi) {
                fprintf(stderr,"NDF cosine range mismatch %zu\n",points);return 1;
            }
            ++points;accepted+=valid;exceptional+=((c&UINT32_C(0x7fffffff))>=UINT32_C(0x7f800000));
        } else if(tag=='C') {
            uint32_t a,e,i,ab,bb,ul,uh,cl,ch,dl,dh;unsigned d,status;
            uint64_t lower,upper;
            if(scanf("%" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu32 " %" SCNu32
                " %" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32
                " %" SCNu64 " %" SCNu64,&a,&e,&d,&i,&ab,&bb,&ul,&uh,&status,&cl,&ch,&dl,&dh,&lower,&upper)!=15)return 2;
            const uint64_t cap=(UINT64_C(2)*i+1)<<(48u-2u*d);
            MtlxVerifiedFixedBounds result={0,cap,1};
            MtlxVerifiedFloatBounds c=cosine_range(a,ul,uh);
            unsigned ns=0;
            if(c.valid) {
                ns=1;
                MtlxVerifiedFloatBounds env[4]={{ab,bb,1},{a,a,1},{e,e,1},c};
                MtlxVerifiedFloatBounds density=mtlx_verified_sampled_cos_density(env);
                if(c.lower!=cl || c.upper!=ch)return 1;
                if(density.valid) {
                    ns=2;
                    if(density.lower!=dl || density.upper!=dh)return 1;
                    MtlxVerifiedFixedBounds l=mtlx_vf_fixed_scaled(dl,d,cap),h=mtlx_vf_fixed_scaled(dh,d,cap);
                    if(!l.valid || !h.valid)return 1;
                    result.lower=l.lower;result.upper=h.upper;
                }
            }
            if(ns!=status || result.lower!=lower || result.upper!=upper || lower>upper || upper>cap) {
                fprintf(stderr,"NDF staged cell mismatch %zu status %u/%u\n",cells,ns,status);return 1;
            }
            MtlxVerifiedNormalCell native=sample_cell(a,e,d,i);
            if(!native.bounds.valid || native.bounds.lower!=lower || native.bounds.upper!=upper ||
               native.fallback!=(status<2)) {
                fprintf(stderr,"NDF factory cell mismatch %zu\n",cells);return 1;
            }
            stage_fail+=(status==0);density_fail+=(status==1);++cells;
        } else return 2;
    }
    if(!feof(stdin) || points!=1440 || cells!=90 || accepted<100 || stage_fail==0 || density_fail==0)return 2;
#ifdef NDF_GRID24
    if(exceptional!=0)return 2;
#else
    if(exceptional==0)return 2;
#endif
    MtlxVerifiedNormalAlbedo coarse=sample_albedo(UINT32_C(0x3f800000),UINT32_C(0x3f000000),3);
    if(!coarse.bounds.valid || coarse.certified || coarse.cells!=8 ||
       coarse.upper_bits!=mtlx_vf_fixed_upper(coarse.bounds.upper) ||
       sample_albedo(UINT32_C(0x3f800000),UINT32_C(0x3f000000),24).bounds.valid ||
       sample_cell(UINT32_C(0x3f800000),UINT32_C(0x3f000000),3,8).bounds.valid)return 1;
    const uint32_t invalid[]={0,UINT32_C(0x80000000),UINT32_C(0xbf000000),UINT32_C(0x3f800001),UINT32_C(0x7f800000),UINT32_C(0x7fc00000)};
    for(size_t i=0;i<sizeof(invalid)/sizeof(invalid[0]);++i)
        if(mtlx_vf_ggx_ndf_cos(invalid[i],0)!=UINT32_C(0x7fc00000))return 1;
    if(mtlx_vf_ggx_ndf_cos(UINT32_C(0x3f800000),UINT32_C(0x3f800001))!=UINT32_C(0x7fc00000))return 1;
    printf("PASS: %zu NDF points (%zu accepted ranges, %zu exceptional cosines), %zu cells (%zu stage/%zu density fallback); FP state and non-RNE rejection\n",points,accepted,exceptional,cells,stage_fail,density_fail);
    return 0;
}
