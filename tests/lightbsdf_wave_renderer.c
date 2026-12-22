/* CPU renderer wrapper, adaptive spectral lanes and sampling regression. */
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include "bsdf_spec.h"
#include "lightbsdf_wave.h"

static void float32_reference(void) {
    LbsParams p={0};
    p.base_weight=1; p.base_metalness=1;
    p.specular_weight=1; p.specular_roughness=.3f; p.specular_ior=1.5f;
    const float nm[3]={450,550,650};
    const double heights[4]={.5,27,138,800}, lengths[3]={100,1000,10000};
    const double f0s[3]={.04,.42,.9};
    LbV wo=lb_v(.2f,.1f,sqrtf(.95f));
    double worst_value=0, worst_pdf=0, worst_coat=0;
    for (int c=0;c<36;c++) {
        double height=heights[c%4], length=lengths[(c/4)%3], f0=f0s[c/12];
        sp_s8_flat((float)f0,p.base_color);
        lbs_prepare(&p);
        LbParams qp; lbs_lane_params(&p,nm,&qp);
        LbsWave w={1,(float)height,(float)length,0,0,0};
        for (int j=0;j<96;j++) {
            float z=.08f+.009f*j, r=sqrtf(1-z*z), phi=j*2.399963229728653f;
            LbV wi=lb_v(r*cosf(phi),r*sinf(phi),z);
            float out[3];
            float pdf=lbs_wave_eval(&p,w,wo,wi,nm,out);
            double pdf_ref=0;
            for (int i=0;i<3;i++) {
                double ax=(double)wo.x+wi.x, ay=(double)wo.y+wi.y, az=(double)wo.z+wi.z;
                double hn=sqrt(ax*ax+ay*ay+az*az);
                double vh=((double)wo.x*ax+(double)wo.y*ay+(double)wo.z*az)/hn;
                if (vh<0) vh=0;
                if (vh>1) vh=1;
                double ff=qp.base_color[i];
                double fresnel=ff+(1-ff)*pow(1-vh,5);
                double scale=length/nm[i], phase=2*M_PI*height/nm[i]*az;
                double den=1+scale*scale*(ax*ax+ay*ay);
                double density=scale*scale*wi.z/(M_PI*den*den);
                double kv=2*M_PI*height/nm[i];
                double fv=ff+(1-ff)*pow(1-(double)wo.z,5);
                double fi=ff+(1-ff)*pow(1-(double)wi.z,5);
                double dv=fv*exp(-pow(2*kv*wo.z,2)), di=fi*exp(-pow(2*kv*wi.z,2));
                double raw=fresnel*(-expm1(-phase*phase));
                double ref=density*fmin(raw,fmin(1-dv,1-di));
                double err=fabs((double)out[i]-ref)/(fabs(ref)+1e-12);
                if (!(err<3e-5)) fprintf(stderr,"float32 cap mismatch: config=%d direction=%d lane=%d got=%.9g ref=%.12g err=%.4g\n",c,j,i,out[i],ref,err);
                if (err>worst_value) worst_value=err;
                assert(err<3e-5);
                pdf_ref += density/6;
            }
            double ep=fabs((double)pdf-pdf_ref)/(fabs(pdf_ref)+1e-12);
            if (ep>worst_pdf) worst_pdf=ep;
            assert(ep<3e-5);
        }
    }
    /* Run the same real comparison through the coated branch, using LightRT's
     * float32 KSkin layer budgets as the endpoint inputs to the real cap. */
    LbsParams cp={0};
    cp.base_weight=1; cp.base_metalness=0; cp.coat_weight=1;
    cp.coat_roughness=.3f; cp.coat_ior=1.5f;
    cp.specular_weight=0; cp.specular_ior=1.5f; cp.specular_roughness=.3f;
    cp.subsurface_weight=1;
    sp_s8_flat(1,cp.coat_color); lbs_skin_defaults(&cp.skin); cp.skin.weight=1; lbs_prepare(&cp);
    LbParams cq; lbs_lane_params(&cp,nm,&cq);
    LbsWave wc={0,0,0,1,20,1000};
    for (int j=0;j<96;j++) {
        float z=.08f+.009f*j, r=sqrtf(1-z*z), phi=j*2.399963229728653f;
        LbV wi=lb_v(r*cosf(phi),r*sinf(phi),z);
        LbState st; assert(lb_prepare(&cq,wo,&st));
        float base[3], out[3];
        double pdf_ref=.5*lbs_eval(&cp,wo,wi,nm,base);  /* a coat leaves half to the base sampler */
        float pdf=lbs_wave_eval(&cp,wc,wo,wi,nm,out);
        LbV a=lb_v(st.v.x+wi.x,st.v.y+wi.y,st.v.z+wi.z), halfv=lb_normalize(a);
        float vh=lb_clamp01(lb_dot(st.v,halfv));
        float old=lb_schlick(st.f0c,vh)*lb_mask(st.ac,st.v,wi.x,wi.y,wi.z)*
                  lb_visible_d(st.ac,st.v,halfv)/(4*vh);
        for (int i=0;i<3;i++) {
            double f=st.f0c, fresnel=f+(1-f)*pow(1-vh,5);
            double scale=1000.0/nm[i], k=2*M_PI*20.0/nm[i];
            double den=1+scale*scale*((double)a.x*a.x+(double)a.y*a.y);
            double density=scale*scale*wi.z/(M_PI*den*den);
            double b=lbs_wave_budget(&st,st.v.z,i), bi=lbs_wave_budget(&st,wi.z,i);
            double fv=f+(1-f)*pow(1-(double)st.v.z,5);
            double d=fmin(b,fv*exp(-pow(2*k*st.v.z,2)));
            double di=fmin(bi,(f+(1-f)*pow(1-(double)wi.z,5))*exp(-pow(2*k*wi.z,2)));
            double raw=fresnel*(-expm1(-pow(k*a.z,2)));
            double wave=density*fmin(raw,fmin(b-d,bi-di));
            double ref=fmax(0.0,(double)base[i]-old)+wave;
            double err=fabs((double)out[i]-ref)/(fabs(ref)+1e-12);
            if (!(err<4e-5)) fprintf(stderr,"coat float mismatch j=%d lane=%d got=%.9g ref=%.12g err=%.4g base=%.9g old=%.9g wave=%.9g b=%.9g bi=%.9g\n",j,i,out[i],ref,err,base[i],old,wave,b,bi);
            if (err>worst_coat) worst_coat=err;
            assert(err<4e-5);
            pdf_ref += .5*density/6;
        }
        assert(fabs((double)pdf-pdf_ref)/(fabs(pdf_ref)+1e-12)<4e-5);
    }
    /* The float32 sampler's actual projected radius follows the Lean inverse. */
    LbSample sample;
    LbsWave ws={1,27,1000,0,0,0};
    assert(lbs_wave_sample(&p,ws,lb_v(0,0,1),.75f,.2f,.3f,.2f,17,nm,&sample));
    double radius=hypot(sample.wi.x,sample.wi.y);
    double radius_ref=(double)nm[0]/ws.correlation_length_nm*sqrt(.2/(1-.2));
    assert(fabs(radius-radius_ref)<2e-6);
    printf("float32-vs-real max relative error: metal=%.3g coat=%.3g pdf=%.3g radius=%.3g\n",
           worst_value,worst_coat,worst_pdf,fabs(radius-radius_ref));
}

/* Lean LightBsdfWaveCoat.coatSkinThrough in double, branch for branch. */
static double lean_coat_through(double a,double f0,double w,double tint,double mu) {
    double t=fmax(0,a-7.0/25), m1=1-mu;
    double up_a=1-113.0/100*(mu/(mu+31.0/50))*(t*t/(t+3.0/40));
    double up_b=17.0/1000+44.0/1000*m1+122.0/1000*m1*m1
                +116.0/100*pow(m1,5)/(1+(74.0/100*a+77.0/10*a*a)/(mu+87.0/1000));
    double raw=f0*up_a+(1-f0)*up_b;
    double upper=fmin(1,fmax(fmax(0,fmin(1,2-64*mu)),raw));
    int ext=a<5.0/64 && mu<=11.0/128;
    if (mu<1.0/16384 || (!ext && mu>=1.0/32)) return tint*fmax(0,1-w*upper);
    double strip=(1-f0)*(4*a/(1+4*a)), previous=fmax(0,1-fmax(9-512*mu,raw)), pass;
    if (!ext && mu<=1.0/64) pass=strip;
    else if (ext) pass=fmax(previous,strip);
    else pass=fmax(previous,fmin(2-64*mu,strip));
    return tint*((1-w)+w*pass);
}

/* Both sides of every branch threshold of lbs_coat_skin_through and
 * lbs_strip_pass, one float apart, against the Lean definition. */
static void coat_through_branches(void) {
    const float edges[5]={1.0f/16384,1.0f/64,1.0f/32,11.0f/128,.5f};
    const float alphas[6]={1.0f/64,nextafterf(5.0f/64,0),5.0f/64,nextafterf(5.0f/64,1),.3f,1};
    const float f0s[3]={0,.04f,.9f}, ws[4]={0,.35f,.8f,1}, tints[2]={1,.6f};
    double worst=0; int n=0;
    for (int e=0;e<5;e++) for (int side=-1;side<=1;side++) for (int a=0;a<6;a++)
    for (int f=0;f<3;f++) for (int c=0;c<4;c++) for (int t=0;t<2;t++) {
        float mu=side?nextafterf(edges[e],side<0?0:1):edges[e];
        LbState s; memset(&s,0,sizeof s);
        s.ac=alphas[a]; s.f0c=f0s[f]; s.p.coat_weight=ws[c]; s.p.coat_color[0]=tints[t];
        double tint=1-(double)ws[c]*(1-(double)tints[t]);
        double ref=lean_coat_through(alphas[a],f0s[f],ws[c],tint,mu);
        double got=lbs_coat_skin_through(&s,mu,0), err=fabs(got-ref);
        if (!(err<1e-6)) fprintf(stderr,"coat-through mu=%.9g a=%.9g f0=%g w=%g got=%.9g ref=%.9g\n",
                                 mu,alphas[a],f0s[f],ws[c],got,ref);
        assert(err<1e-6 && got>=0 && got<=1);
        if (err>worst) worst=err;
        n++;
    }
    printf("coat-through branches: %d cases, max absolute error %.3g\n",n,worst);
}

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
    float32_reference();
    coat_through_branches();
    v3 N = v3_make(0,0,1), wo = v3_make(.6f,0,.8f);
    for (int orders=0; orders<2; ++orders)
    for (int skin=0; skin<2; ++skin) for (int m=0; m<3; ++m) {
        if (orders && !m) continue;
        SpecSurface s;
        init(&s,skin,m*.5f);
        s.wave[6]=orders;
        if (orders) { s.wave[1]=138; s.wave[4]=80; }   /* several lobes */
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
                float h=skin?s.wave[4]:s.wave[1], kphase=2*LB_PI*h/nm[k];
                float budget=1;
                if (skin) budget=fminf(lb_albedo_upper(st.ac,st.f0c,st.v.z),
                                      1-lbs_coat_skin_through(&st,st.v.z,k));
                float f0=skin?st.f0c:p.base_color[k];
                quad[k]+=m*.5f*fminf(budget,lb_schlick(f0,.8f)*expf(-powf(2*kphase*.8f,2)));
            }
        }
        for(int k=0;k<3;k++) {
            double avg=sum[k]/n, se=sqrt(fmax(0,sq[k]/n-avg*avg)/n);
            printf("orders=%d skin=%d mix=%.1f lane=%d quadrature=%.6f sample=%.6f se=%.6f\n",orders,skin,m*.5,k,quad[k],avg,se);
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
        for (int orders=0; orders<2; ++orders) {
        SpecSurface s;
        init(&s,1,1);
        s.wave[6]=orders;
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
                printf("skin-strip orders=%d mu=%.7f lane=%d energy=%.7f\n",orders,mu,k,energy[k]);
                assert(energy[k] <= 1.001);
            }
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
