/* Integration test: real XML/doc/eval dispatch selects the strict trig backend. */
#include "mtlx_doc.h"
#include "mtlx_eval.h"
#include "verified_math.h"
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t bits(float x) { uint32_t b; memcpy(&b,&x,4); return b; }
static float from_bits(uint32_t b) { float x; memcpy(&x,&b,4); return x; }
static MtlxValue eval(const char *body) {
    char xml[4096];
    snprintf(xml,sizeof(xml),"<materialx version=\"1.39\"><nodegraph name=\"g\">%s</nodegraph></materialx>",body);
    MtlxDoc *doc=mtlx_load_string(xml);
    if (!doc) exit(2);
    int id=mtlx_find_node(doc,0,"n");
    if (id<0) exit(2);
    ShadeContext ctx;
    memset(&ctx,0,sizeof(ctx));
    ctx.doc=doc; ctx.P=v3_make(.125f,.5f,.75f); ctx.Ng=ctx.Ns=v3_make(0,1,0);
    ctx.dpdu=v3_make(1,0,0); ctx.dpdv=v3_make(0,0,1);
    ctx.memo=calloc((size_t)doc->nnode,sizeof(MtlxValue));
    ctx.memo_done=calloc((size_t)doc->nnode,1);
    if (!ctx.memo || !ctx.memo_done) exit(2);
    MtlxValue out=mtlx_eval_node_test(&ctx,id);
    free(ctx.memo); free(ctx.memo_done); mtlx_free(doc);
    return out;
}
static unsigned calls;
static int spy(float x,float *s,float *c) { (void)x; ++calls; *s=0; *c=1; return 1; }

int main(void) {
    const uint32_t cases[]={0,0x80000000,0x3f800000,0xbf800000,0x584cbed5,
        0xd84cbed5,0x7f7fffff,0xff7fffff,1,0x80000001,0x3f490fdb,0x3fc90fdb};
    unsigned different=0;
    for (unsigned i=0;i<sizeof(cases)/sizeof(cases[0]);++i) {
        float x=from_bits(cases[i]);
        MtlxVerifiedSinCos expected;
        if (!mtlx_verified_sincos(cases[i],&expected)) return 77;
        for (unsigned which=0;which<2;++which) {
            char body[256];
            snprintf(body,sizeof(body),"<%s name=\"n\" type=\"float\"><input name=\"in\" type=\"float\" value=\"%.9g\"/></%s>",which?"cos":"sin",(double)x,which?"cos":"sin");
            if (!mtlx_verified_math_enable(0)) return 2;
            uint32_t reference=bits(eval(body).v[0]);
            if (reference!=bits(which?cosf(x):sinf(x))) return 1;
            if (!mtlx_verified_math_enable(1)) return 2;
            uint32_t got=bits(eval(body).v[0]);
            uint32_t want=which?expected.cos_bits:expected.sin_bits;
            if (got!=want) {
                fprintf(stderr,"graph trig mismatch %08x %u: %08x != %08x\n",cases[i],which,got,want);
                return 1;
            }
            different+=(got!=reference);
            if (!mtlx_verified_math_enable(0) || bits(eval(body).v[0])!=reference) return 1;
        }
    }
    if (!different) { fputs("cases did not distinguish strict and libm paths\n",stderr); return 1; }
    mtlx_eval_set_sincos_backend(spy);
    const char *rot="<rotate2d name=\"n\" type=\"vector2\"><input name=\"in\" type=\"vector2\" value=\".25,.75\"/><input name=\"amount\" type=\"float\" value=\"23\"/></rotate2d>";
    MtlxValue r=eval(rot);
    if (calls<2 || r.v[0]!=.25f || r.v[1]!=.75f) return 1;
    calls=0;
    eval("<unifiednoise3d name=\"n\" type=\"float\"><input name=\"jitter\" type=\"float\" value=\".3\"/></unifiednoise3d>");
    if (calls<2) return 1;
    if (fesetround(FE_UPWARD)) return 2;
    if (mtlx_verified_math_enable(1) || fegetround()!=FE_UPWARD) return 1;
    /* Rejected activation preserves the previously installed backend. */
    calls=0; eval(rot); if (calls<2) return 1;
    if (fesetround(FE_TONEAREST) || !mtlx_verified_math_enable(1)) return 2;
    r=eval(rot);
    if (!isfinite(r.v[0]) || !isfinite(r.v[1])) return 1;
    mtlx_verified_math_enable(0);
    printf("PASS: graph trig selection, rotation/noise dispatch, reference restoration, FP-mode rejection (%u distinguishing cases)\n",different);
    return 0;
}
