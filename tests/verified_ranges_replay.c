#include "verified_ranges.h"
#include "verified_float.h"
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <mpfr.h>
#include <stdio.h>
#include <string.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif

static float as_float(uint32_t b) { float x; memcpy(&x,&b,sizeof(x)); return x; }
static MtlxVerifiedFloatBounds run(const char *op,MtlxVerifiedFloatBounds a,MtlxVerifiedFloatBounds b) {
    if (!strcmp(op,"point")) return mtlx_vf_range_point(a.lower);
    if (!strcmp(op,"checked")) return mtlx_vf_range_checked(a);
    if (!strcmp(op,"sign")) {
        unsigned code=mtlx_vf_range_sign(a);
        return mtlx_vf_range_point(code==1?0x3f800000:code==2?0x40000000:0);
    }
    if (!strcmp(op,"add")) return mtlx_vf_range_add(a,b);
    if (!strcmp(op,"sub")) return mtlx_vf_range_sub(a,b);
    if (!strcmp(op,"neg")) return mtlx_vf_range_neg(a);
    if (!strcmp(op,"mul")) return mtlx_vf_range_mul(a,b);
    if (!strcmp(op,"inv")) return mtlx_vf_range_inv(a);
    if (!strcmp(op,"div")) return mtlx_vf_range_div(a,b);
    return mtlx_vf_range_sqrt(a);
}

int main(void) {
    if (!mtlx_verified_float_supported()) return 77;
    MtlxVerifiedFloatBounds unit={0,0x3f800000,1};
    if (fesetround(FE_UPWARD)) return 2;
    if (mtlx_vf_range_add(unit,unit).valid || fegetround()!=FE_UPWARD) return 1;
    if (fesetround(FE_TONEAREST)) return 2;
    MtlxVerifiedFloatBounds invalid=unit; invalid.valid=0;
    if (mtlx_vf_range_add(invalid,unit).valid || mtlx_vf_range_neg(invalid).valid) return 1;
    invalid.valid=2;
    if (mtlx_vf_range_sqrt(invalid).valid) return 1;
    mpfr_t a[3],b[3],exact_lo,exact_hi,lower,upper;
    for (unsigned i=0;i<3;++i) { mpfr_init2(a[i],256); mpfr_init2(b[i],256); }
    mpfr_inits2(256,exact_lo,exact_hi,lower,upper,(mpfr_ptr)0);
    size_t count=0,samples=0,rejected=0;
    char op[16];
    uint32_t al,au,bl,bu,lo,hi;
    unsigned valid;
    while (scanf("%15s %" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu32,
                  op,&al,&au,&bl,&bu,&valid,&lo,&hi)==8) {
        MtlxVerifiedFloatBounds ra={al,au,1},rb={bl,bu,1};
        feraiseexcept(FE_DIVBYZERO);
        int flags=fetestexcept(FE_ALL_EXCEPT),rounding=fegetround();
#if defined(__SSE__)
        unsigned csr=_mm_getcsr();
#endif
        MtlxVerifiedFloatBounds out=run(op,ra,rb);
        if (out.valid!=valid || out.lower!=lo || out.upper!=hi ||
            flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
            || csr!=_mm_getcsr()
#endif
            ) {
            fprintf(stderr,"range mismatch/state leak row %zu: %s %08" PRIx32 ":%08" PRIx32 " %08" PRIx32 ":%08" PRIx32
                " expected %u/%08" PRIx32 "/%08" PRIx32 " got %u/%08" PRIx32 "/%08" PRIx32 "\n",
                count,op,al,au,bl,bu,valid,lo,hi,out.valid,out.lower,out.upper);
            return 1;
        }
        ++count;
        if (!valid) { ++rejected; continue; }
        if (!isfinite(as_float(lo)) || !isfinite(as_float(hi))) return 1;
        mpfr_set_flt(lower,as_float(lo),MPFR_RNDN); mpfr_set_flt(upper,as_float(hi),MPFR_RNDN);
        mpfr_set_flt(a[0],as_float(al),MPFR_RNDN); mpfr_set_flt(a[2],as_float(au),MPFR_RNDN);
        mpfr_set_flt(b[0],as_float(bl),MPFR_RNDN); mpfr_set_flt(b[2],as_float(bu),MPFR_RNDN);
        mpfr_add(a[1],a[0],a[2],MPFR_RNDN); mpfr_div_2ui(a[1],a[1],1,MPFR_RNDN);
        mpfr_add(b[1],b[0],b[2],MPFR_RNDN); mpfr_div_2ui(b[1],b[1],1,MPFR_RNDN);
        if (!strcmp(op,"sign")) {
            if ((lo==0x3f800000 && mpfr_sgn(a[2])>0) ||
                (lo==0x40000000 && mpfr_sgn(a[0])<=0)) return 1;
            continue;
        }
        int binary=!strcmp(op,"add") || !strcmp(op,"sub") || !strcmp(op,"mul") || !strcmp(op,"div");
        unsigned na=!strcmp(op,"point")?1:3,nb=binary?3:1;
        for (unsigned i=0;i<na;++i) for (unsigned j=0;j<nb;++j) {
            if (!strcmp(op,"point")) { mpfr_set(exact_lo,a[0],MPFR_RNDD); mpfr_set(exact_hi,a[0],MPFR_RNDU); }
            else if (!strcmp(op,"checked")) { mpfr_set(exact_lo,a[i],MPFR_RNDD); mpfr_set(exact_hi,a[i],MPFR_RNDU); }
            else if (!strcmp(op,"add")) { mpfr_add(exact_lo,a[i],b[j],MPFR_RNDD); mpfr_add(exact_hi,a[i],b[j],MPFR_RNDU); }
            else if (!strcmp(op,"sub")) { mpfr_sub(exact_lo,a[i],b[j],MPFR_RNDD); mpfr_sub(exact_hi,a[i],b[j],MPFR_RNDU); }
            else if (!strcmp(op,"neg")) { mpfr_neg(exact_lo,a[i],MPFR_RNDD); mpfr_neg(exact_hi,a[i],MPFR_RNDU); }
            else if (!strcmp(op,"mul")) { mpfr_mul(exact_lo,a[i],b[j],MPFR_RNDD); mpfr_mul(exact_hi,a[i],b[j],MPFR_RNDU); }
            else if (!strcmp(op,"inv")) { mpfr_ui_div(exact_lo,1,a[i],MPFR_RNDD); mpfr_ui_div(exact_hi,1,a[i],MPFR_RNDU); }
            else if (!strcmp(op,"div")) { mpfr_div(exact_lo,a[i],b[j],MPFR_RNDD); mpfr_div(exact_hi,a[i],b[j],MPFR_RNDU); }
            else if (!strcmp(op,"sqrt")) { mpfr_sqrt(exact_lo,a[i],MPFR_RNDD); mpfr_sqrt(exact_hi,a[i],MPFR_RNDU); }
            else return 2;
            if (!mpfr_number_p(exact_lo) || !mpfr_number_p(exact_hi) ||
                mpfr_cmp(lower,exact_lo)>0 || mpfr_cmp(upper,exact_hi)<0) {
                fprintf(stderr,"directed MPFR range failure row %zu: %s (%u,%u)\n",count-1,op,i,j);
                return 1;
            }
            ++samples;
        }
    }
    for (unsigned i=0;i<3;++i) { mpfr_clear(a[i]); mpfr_clear(b[i]); }
    mpfr_clears(exact_lo,exact_hi,lower,upper,(mpfr_ptr)0);
    if (!feof(stdin) || count<50000 || samples<100000 || rejected<1000) return 2;
    printf("PASS: %zu interval model cases, %zu directed MPFR sample enclosures, %zu explicit rejections; FP flags/rounding/MXCSR preserved\n",count,samples,rejected);
    return 0;
}
