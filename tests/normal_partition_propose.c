/* Test-only partition proposer. The checker, not this heuristic, certifies it. */
#include "verified_normal_program.h"
#include "verified_float.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint32_t bits(float x) { uint32_t b; memcpy(&b,&x,4); return b; }
int main(int argc,char **argv) {
    if (argc!=4 || !mtlx_verified_float_supported()) return 2;
    uint32_t alpha=(uint32_t)strtoul(argv[1],0,0),eta=(uint32_t)strtoul(argv[2],0,0);
    unsigned depth=(unsigned)strtoul(argv[3],0,0);
    if (depth>23) return 2;
    unsigned count=1u<<depth;
    for (unsigned i=0;i<count;++i) {
        uint32_t lo=bits((float)i/(float)count),hi=bits((float)(i+1)/(float)count);
        MtlxVerifiedFloatBounds env[3]={{lo,hi,1},{alpha,alpha,1},{eta,eta,1}};
        MtlxVerifiedFloatBounds out=mtlx_verified_normal_density(env);
        printf("%u %u %d %u %u\n",lo,hi,out.valid,out.lower,out.upper);
    }
    return 0;
}
