#include "verified_normal_program.h"
#include "verified_float.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void) {
    if (!mtlx_verified_float_supported()) return 77;
    uint32_t lo,hi,alpha,eta,rl,ru; unsigned valid;
    size_t count=0,accepted=0;
    while (scanf("%" SCNu32 " %" SCNu32 " %" SCNu32 " %" SCNu32 " %u %" SCNu32 " %" SCNu32,
        &lo,&hi,&alpha,&eta,&valid,&rl,&ru)==7) {
        MtlxVerifiedFloatBounds env[3]={{lo,hi,1},{alpha,alpha,1},{eta,eta,1}};
        feraiseexcept(FE_DIVBYZERO);
        int flags=fetestexcept(FE_ALL_EXCEPT), rounding=fegetround();
#if defined(__SSE__)
        unsigned csr=_mm_getcsr();
#endif
        MtlxVerifiedFloatBounds out=mtlx_verified_normal_density(env);
        if (out.valid!=valid || out.lower!=rl || out.upper!=ru || flags!=fetestexcept(FE_ALL_EXCEPT) || rounding!=fegetround()
#if defined(__SSE__)
            || csr!=_mm_getcsr()
#endif
        ) { fprintf(stderr,"normal program mismatch/state leak row %zu\n",count); return 1; }
        ++count; accepted+=valid;
    }
    if (!feof(stdin) || count!=960 || accepted<400 || accepted==count) return 2;
    printf("PASS: %zu generated GGX interval programs, %zu accepted, %zu unresolved; FP state preserved\n",count,accepted,count-accepted);
    return 0;
}
