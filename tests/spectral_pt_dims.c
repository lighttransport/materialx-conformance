/* Logs the random dimensions each branch of LightRT's spt_k_shade reads.
 * scripts/check-spectral-pt-dims.py builds this against a copy of spt_kernel.h whose
 * spt_rnd returns spt_hook(dim, value), and compares the output with Lean's stepDims.
 * One line per branch: name, count, union of dimensions; exit 1 on a repeated read. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned log_dim[64], nlog;
static int perturb;
static float spt_hook(unsigned dim, float u) {
    /* the flight of a boundary hit is the first read of 0 and of 7 */
    if (perturb && (dim == 0u || dim == 7u)) {
        int first = 1;
        for (unsigned k = 0; k < nlog; k++) first = first && log_dim[k] != dim;
        if (first) u = u < .5f ? u+.5f : u-.5f;
    }
    if (nlog < 64) log_dim[nlog++] = dim;
    return u;
}
#include "spt_kernel.h"

typedef struct { SptPath p; SptRay r, sr; SptShadow sh; } Out;
enum { N = 20000, NB = 13 };
static const char *names[NB] = {"scatter","insideReflect false","insideReflect true","exit false","exit true",
    "reflect false","reflect true","enter false","enter true","backscatter","diffuse","lightBsdf","glass"};
static unsigned long count[NB];
static unsigned used[NB];
static int bad;
static float rec[SPT_GR_N];  /* the hit's record, as a graph program writes it */

static void step(const SptKScene *s, unsigned i, int medium, int hit, unsigned tri, Out *o) {
    memset(o,0,sizeof *o);
    for (int j=0;j<SPT_NLAMBDA;j++) { o->p.T[j] = 1; o->p.lam[j] = 550; }
    o->p.alive = 1; o->p.sample = i; o->p.depth = 2; o->p.medium = medium;
    float c = .05f+.9f*(float)(i%97)/97, z = medium ? c : -c;
    SptRay r = {{0,0,medium ? -1 : 1},0,{sqrtf(1-c*c),0,z},.7f};
    SptHit h = {.6f,.25f,.25f,hit ? tri : SPT_NO_HIT};
    o->r = r; nlog = 0;
    float xyz[3] = {0}, bands[SPT_NBANDS] = {0};
    spt_k_shade(s,0,&o->p,&o->r,&h,&o->sr,&o->sh,xyz,bands,NULL);
}

int main(void) {
    static const float verts[27] = {-1,-1,0, 3,-1,0, -1,3,0,   -1,-1,2, -1,3,2, 3,-1,2,
                                    -1,-1,0, 3,-1,0, -1,3,0};
    static float uvs[18], nrm[27], tex[8*SPT_NB+2*SPT_GGX_NE+SPT_LB_N], cmf[3*SPT_NB];
    static const uint32_t mat[3] = {0,1,2}, lights[1] = {1};
    static const float one[1] = {1}, tri_light[3] = {-1,0,-1}, cdf[3] = {0,.5f,1};
    for (int i=0;i<SPT_NB;i++) for (int k=0;k<8;k++) tex[k*SPT_NB+i] = k == 5 ? 0 : k == 4 ? .5f : 1;
    for (int i=0;i<SPT_GGX_NE;i++) { tex[8*SPT_NB+i] = .1f; tex[8*SPT_NB+SPT_GGX_NE+i] = .8f; }
    float *lb = tex+8*SPT_NB+2*SPT_GGX_NE;  /* half a wave coat, so every lobe is drawn */
    lb[SPT_LB_ROUGH] = .5f; lb[SPT_LB_SPEC] = 1; lb[SPT_LB_IOR] = 1.5f;
    lb[SPT_LB_COAT] = 1; lb[SPT_LB_COAT_ROUGH] = .3f; lb[SPT_LB_COAT_IOR] = 1.6f;
    lb[SPT_LB_WAVE+3] = .5f; lb[SPT_LB_WAVE+4] = 50; lb[SPT_LB_WAVE+5] = 2000; lb[SPT_LB_WAVE+6] = 1;
    memcpy(rec,lb,SPT_LB_N*sizeof *lb); /* half clear, half coated diffuse */
    rec[SPT_LB_WAVE+3] = 0; rec[SPT_GR_BASEW] = 1; rec[SPT_GR_TRANS] = .5f;
    for (int c=0;c<3;c++) rec[SPT_GR_BASE+c] = rec[SPT_GR_COATC+c] = rec[SPT_GR_TRANSC+c] = .9f;
    for (int rough=0;rough<2;rough++) for (int back=0;back<2;back++) {
        SptMatK m[3];
        memset(m,0,sizeof m);
        m[0].sss = 1; m[0].eta = 1.4f; m[0].g = .8f; m[0].alpha = rough ? .3f : 0;
        m[0].ss_off = 0; m[0].sa_off = 4*SPT_NB; m[0].e_off = 8*SPT_NB; m[0].exit_norm = 1;
        m[0].bt_off = SPT_NB; m[0].br_off = back ? SPT_NB : 5*SPT_NB;
        m[0].bt_wh = m[0].br_wh = 1u|1u<<16;
        m[1].emissive = 1; m[1].ke_w = m[1].ke_h = m[1].kd_w = m[1].kd_h = 1;
        m[2].kd_off = 4*SPT_NB; m[2].kd_w = m[2].kd_h = 1;
        SptKScene s;
        memset(&s,0,sizeof s);
        s.verts = verts; s.uvs = uvs; s.nrm = nrm; s.mat = mat; s.mats = m; s.tex = tex; s.cmf = cmf;
        s.light_tris = lights; s.light_cdf = s.light_pmf = one; s.tri_light = tri_light; s.nlights = 1;
        s.env_off = 6*SPT_NB; s.env_w = 1; s.env_h = 2; s.env_n = 2; s.env_cdf = cdf;
        s.rec = rec; s.has_sun = 1; s.sun_dir[2] = 1; s.sun_omc = 1e-3f; s.sun_off = 7*SPT_NB;
        s.p_sun = s.p_env = s.p_light = 1.f/3; s.eps = 1e-4f; s.spp = 1; s.max_depth = 8;
        for (int mode=0;mode<6;mode++) for (unsigned i=0;i<N;i++) {
            Out o, q;
            unsigned d[64], n, from = 0, set = 0;
            m[2].lb = mode >= 4 ? 8*SPT_NB+2*SPT_GGX_NE : 0;
            s.glass = m[2].g_n = mode == 5;
            m[2].g_flags = mode == 5 ? SPT_GF_GLASS : 0;
            step(&s,i,mode < 2,mode > 0,mode >= 3 ? 2 : 0,&o);
            n = nlog; memcpy(d,log_dim,sizeof d);
            if (mode < 2 && n < 2) continue;    /* roulette ended the path first */
            int saw8 = 0, b;
            for (unsigned k=0;k<n;k++) saw8 |= d[k] == 8;
            if (mode == 0) b = 0;
            else if (mode == 1) b = (o.p.medium ? 1 : 3)+rough;
            else if (mode >= 3) b = mode+7;
            else b = o.p.medium ? 7+rough : saw8 ? 9 : 5+rough;
            if (b == 3 || b == 4) {
                /* the flight drawn before leaving must have no effect; then drop it */
                perturb = 1; step(&s,i,1,1,0,&q); perturb = 0;
                if (memcmp(&o,&q,sizeof o)) { printf("FAIL exit depends on its flight\n"); return 1; }
                if (!(n > 3 && d[1] == 0 && d[2] == 7)) { printf("FAIL exit read order\n"); return 1; }
                d[2] = d[0]; from = 2;
            }
            for (unsigned k=from;k<n;k++) {
                /* two consecutive tests of the same uniform 9 against the same q */
                if (d[k] == 9 && k > from && d[k-1] == 9) continue;
                if (set>>d[k]&1 && !bad) { bad = 1; printf("FAIL %s reads %u twice\n",names[b],d[k]); }
                set |= 1u<<d[k];
            }
            count[b]++; used[b] |= set;
        }
    }
    for (int b=0;b<NB;b++) {
        printf("%s: %lu:",names[b],count[b]);
        for (int k=0;k<32;k++) if (used[b]>>k&1) printf(" %d",k);
        printf("\n");
    }
    return bad;
}
