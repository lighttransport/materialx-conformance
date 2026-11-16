#include "verified_bounds.h"
#include "verified_float.h"
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <mpfr.h>
#include <stdio.h>
#include <string.h>

static float as_float(uint32_t bits) { float f; memcpy(&f,&bits,sizeof(f)); return f; }
static MtlxVerifiedFloatBounds run(const char *op,uint32_t x,uint32_t y) {
    if (!strcmp(op,"add")) return mtlx_vf_bound_add(x,y);
    if (!strcmp(op,"sub")) return mtlx_vf_bound_sub(x,y);
    if (!strcmp(op,"mul")) return mtlx_vf_bound_mul(x,y);
    if (!strcmp(op,"div")) return mtlx_vf_bound_div(x,y);
    return mtlx_vf_bound_sqrt(x);
}

int main(void) {
    if (!mtlx_verified_float_supported()) return 77;
    const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
    for (unsigned i=0;i<sizeof(modes)/sizeof(modes[0]);++i) {
        if (fesetround(modes[i])) return 2;
        MtlxVerifiedFloatBounds b=mtlx_vf_bound_add(0x3f800000,0x3f800000);
        if (b.valid || fegetround()!=modes[i]) return 1;
    }
    if (fesetround(FE_TONEAREST)) return 2;
    mpfr_t a,b,exact_lo,exact_hi,lower,upper;
    mpfr_inits2(256,a,b,exact_lo,exact_hi,lower,upper,(mpfr_ptr)0);
    size_t count=0,checked=0,rejected=0;
    uint32_t x,y,lo,hi;
    unsigned valid;
    char op[16];
    while (scanf("%15s %" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu32,
                  op,&x,&y,&valid,&lo,&hi)==6) {
        feraiseexcept(FE_DIVBYZERO);
        int before=fetestexcept(FE_ALL_EXCEPT);
        MtlxVerifiedFloatBounds out=run(op,x,y);
        if (out.valid!=valid || out.lower!=lo || out.upper!=hi || before!=fetestexcept(FE_ALL_EXCEPT)) {
            fprintf(stderr,"enclosure mismatch row %zu: %s %08" PRIx32 " %08" PRIx32
                " expected %u/%08" PRIx32 "/%08" PRIx32 " got %u/%08" PRIx32 "/%08" PRIx32 "\n",
                count,op,x,y,valid,lo,hi,out.valid,out.lower,out.upper);
            return 1;
        }
        ++count;
        if (!valid) { ++rejected; continue; }
        if (!isfinite(as_float(x)) || !isfinite(as_float(y)) ||
            !isfinite(as_float(lo)) || !isfinite(as_float(hi))) return 1;
        mpfr_set_flt(a,as_float(x),MPFR_RNDN); mpfr_set_flt(b,as_float(y),MPFR_RNDN);
        mpfr_set_flt(lower,as_float(lo),MPFR_RNDN); mpfr_set_flt(upper,as_float(hi),MPFR_RNDN);
        if (!strcmp(op,"add")) { mpfr_add(exact_lo,a,b,MPFR_RNDD); mpfr_add(exact_hi,a,b,MPFR_RNDU); }
        else if (!strcmp(op,"sub")) { mpfr_sub(exact_lo,a,b,MPFR_RNDD); mpfr_sub(exact_hi,a,b,MPFR_RNDU); }
        else if (!strcmp(op,"mul")) { mpfr_mul(exact_lo,a,b,MPFR_RNDD); mpfr_mul(exact_hi,a,b,MPFR_RNDU); }
        else if (!strcmp(op,"div")) { mpfr_div(exact_lo,a,b,MPFR_RNDD); mpfr_div(exact_hi,a,b,MPFR_RNDU); }
        else if (!strcmp(op,"sqrt")) { mpfr_sqrt(exact_lo,a,MPFR_RNDD); mpfr_sqrt(exact_hi,a,MPFR_RNDU); }
        else return 2;
        if (!mpfr_number_p(exact_lo) || !mpfr_number_p(exact_hi) ||
            mpfr_cmp(lower,exact_lo)>0 || mpfr_cmp(upper,exact_hi)<0) {
            fprintf(stderr,"MPFR enclosure failure row %zu: %s %08" PRIx32 " %08" PRIx32 "\n",count-1,op,x,y);
            return 1;
        }
        ++checked;
    }
    mpfr_clears(a,b,exact_lo,exact_hi,lower,upper,(mpfr_ptr)0);
    if (!feof(stdin) || count<60000 || checked<20000 || rejected<1000) return 2;
    printf("PASS: %zu model bounds; %zu independent directed MPFR-256 enclosures; %zu explicit rejections; caller FP state preserved\n",
           count,checked,rejected);
    return 0;
}
