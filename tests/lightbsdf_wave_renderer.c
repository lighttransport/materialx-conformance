/* CPU renderer wrapper, adaptive spectral lanes and sampling regression. */
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "bsdf_spec.h"

static void init(SpecSurface *s, int skin, float mix) {
    memset(s, 0, sizeof(*s));
    lbs_skin_defaults(&s->lp.skin);
    s->lp.skin.weight = skin;
    s->lp.subsurface_weight = skin;
    s->lp.base_metalness = 1-skin;
    s->lp.coat_weight = skin;
    s->lp.coat_roughness = .3f;
    s->lp.coat_ior = 1.5f;
    s->lp.specular_ior = 1.4f;
    s->lp.specular_roughness = .3f;
    s->lp.specular_weight = 1;
    sp_s8_flat(1, s->lp.coat_color);
    s->wave[0] = mix; s->wave[1] = 27; s->wave[2] = 1000;
    s->wave[3] = mix; s->wave[4] = 20; s->wave[5] = 1000;
    s->any_var = s->use_var[SPEC_BASE] = 1;
    SpCurve *c = &s->var[SPEC_BASE].curve;
    s->var[SPEC_BASE].kind = SPV_CURVE;
    c->n = 2; c->lam[0] = 380; c->lam[1] = 780;
    c->val[0] = .2f; c->val[1] = .9f;
    spv_curve_finish(c);
}

int main(void) {
    float nm[3] = {450, 550, 650};
    v3 N = v3_make(0,0,1), wo = v3_make(.6f,0,.8f);
    for (int skin=0; skin<2; ++skin) for (int m=0; m<3; ++m) {
        SpecSurface s;
        init(&s,skin,m*.5f);
        pcg32 rng; pcg32_seed(&rng, 711+m+skin, 19);
        double sum[3]={0}, sq[3]={0}, quad[3]={0};
        const int n=600000;
        for (int i=0; i<n; ++i) {
            SpecSample bs;
            if (spec_sample(&s,N,wo,&rng,nm,&bs)) for(int k=0;k<3;k++) {
                assert(isfinite(bs.weight[k]) && bs.weight[k]>=0);
                sum[k]+=bs.weight[k]; sq[k]+=bs.weight[k]*bs.weight[k];
            }
            float z=(i+.5f)/n, r=sqrtf(1-z*z), phi=i*2.399963229728653f;
            v3 wi=v3_make(r*cosf(phi),r*sinf(phi),z);
            float f[3]; spec_eval(&s,N,wo,wi,nm,f);
            for(int k=0;k<3;k++) quad[k]+=2*M_PI*f[k]*z/n;
        }
        /* Smooth mirror mass is integrated separately. */
        if (m) {
            LbParams p; spec_lane_params(&s,nm,&p);
            LbState st; lb_prepare(&p,lb_v(.6f,0,.8f),&st);
            for(int k=0;k<3;k++) {
                float h=skin?20:27, kphase=2*LB_PI*h/nm[k];
                float budget=1;
                if (skin) budget=fminf(lb_albedo_upper(st.ac,st.f0c,st.v.z),
                                      1-lbs_coat_skin_through(&st,st.v.z,k));
                float f0=skin?st.f0c:p.base_color[k];
                quad[k]+=m*.5f*fminf(budget,lb_schlick(f0,.8f)*expf(-powf(2*kphase*.8f,2)));
            }
        }
        for(int k=0;k<3;k++) {
            double avg=sum[k]/n, se=sqrt(fmax(0,sq[k]/n-avg*avg)/n);
            printf("skin=%d mix=%.1f lane=%d quadrature=%.6f sample=%.6f se=%.6f\n",skin,m*.5,k,quad[k],avg,se);
            fflush(stdout);
            assert(quad[k] < 1.0001 && fabs(avg-quad[k]) < 5*se+0.0002);
        }
    }
    /* Exercise both sides of the calibrated KSkin grazing-strip boundaries.
     * Integrate the continuous response and add the discrete mirror mass. */
    {
        const float mus[] = {1.0f/16384, 1.0f/8192, 1.0f/64, .016f,
                             1.0f/32, .032f, 11.0f/128, .087f, .5f};
        const int n = 120000;
        SpecSurface s;
        init(&s,1,1);
        LbParams p; spec_lane_params(&s,nm,&p);
        for (size_t j=0; j<sizeof(mus)/sizeof(mus[0]); ++j) {
            float mu=mus[j];
            v3 grazing_wo=v3_make(sqrtf(1-mu*mu),0,mu);
            LbState st; lb_prepare(&p,lb_v(grazing_wo.x,0,mu),&st);
            double energy[3]={0};
            for (int i=0;i<n;i++) {
                float z=(i+.5f)/n, r=sqrtf(1-z*z), phi=i*2.399963229728653f;
                v3 wi=v3_make(r*cosf(phi),r*sinf(phi),z);
                float f[3]; spec_eval(&s,N,grazing_wo,wi,nm,f);
                for (int k=0;k<3;k++) {
                    assert(isfinite(f[k]) && f[k]>=0);
                    energy[k] += 2*M_PI*f[k]*z/n;
                }
            }
            for (int k=0;k<3;k++) {
                float b=fminf(lb_albedo_upper(st.ac,st.f0c,mu),
                              1-lbs_coat_skin_through(&st,mu,k));
                float phase=4*LB_PI*20/nm[k]*mu;
                float d=fminf(b,lb_schlick(st.f0c,mu)*expf(-phase*phase));
                energy[k] += d;
                printf("skin-strip mu=%.7f lane=%d energy=%.7f\n",mu,k,energy[k]);
                assert(energy[k] <= 1.001);
            }
        }
    }
    /* The path tracer computes the relocated skin contribution by subtracting
     * a copy with skin and subsurface colour removed. The coat must cancel. */
    SpecSurface skin, no_skin;
    init(&skin, 1, 1);
    no_skin = skin;
    no_skin.lp.skin.weight = 0;
    memset(no_skin.lp.subsurface_color, 0, sizeof no_skin.lp.subsurface_color);
    v3 wi = v3_make(-.2f,.3f,sqrtf(.87f));
    float skin_on[3], skin_off[3], bare_on[3], bare_off[3];
    spec_eval(&skin,N,wo,wi,nm,skin_on);
    spec_eval(&no_skin,N,wo,wi,nm,bare_on);
    skin.wave[3] = no_skin.wave[3] = 0;
    spec_eval(&skin,N,wo,wi,nm,skin_off);
    spec_eval(&no_skin,N,wo,wi,nm,bare_off);
    for (int k=0;k<3;k++)
        assert(fabsf((skin_on[k]-skin_off[k])-(bare_on[k]-bare_off[k]))<1e-6f);
}
