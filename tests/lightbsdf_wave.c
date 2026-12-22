/* cc -O2 -I../lightrt/examples/mtlxrender tests/lightbsdf_wave.c -lm */
#include <stdio.h>
#include <assert.h>
#include "lightbsdf_wave.h"

static float uniform(void) {
    static unsigned state = 123;
    state = state*1664525u + 1013904223u;
    return (state>>8)*0x1p-24f;
}

int main(int argc, char **argv) {
    LbsWave w = {1,27,1000,1,20,1000};
    float nm[] = {450,550,650};
    /* Orthographic spheres under a finite overhead panel. Each row is a
     * material, left legacy, right wave. Three wavelength preview only. */
    FILE *image = argc>1 ? fopen(argv[1],"wb") : NULL;
    if (image) fprintf(image,"P6\n192 192\n255\n");
    for (int skin=0;skin<2;skin++) {
        LbsParams p = {0};
        lbs_skin_defaults(&p.skin);
        p.skin.weight = p.subsurface_weight = p.coat_weight = skin;
        p.base_metalness = 1-skin;
        p.specular_roughness = p.coat_roughness = .3f;
        p.specular_ior = 1.4f;
        p.coat_ior = 1.5f;
        p.specular_weight = 1;
        sp_s8_flat(1,p.coat_color);
        sp_s8_flat(.8f,p.base_color);
        if (image) {
            float rgb[3]={650,550,450};
            for (int y=0;y<96;y++) for (int x=0;x<192;x++) {
                float a=(x%96-47.5f)/45, b=(47.5f-y)/45;
                float z=sqrtf(fmaxf(0,1-a*a-b*b));
                float color[3]={0};
                LbsWave mode=x<96 ? (LbsWave){0} : w;
                for (int k=0;z>0 && k<128;k++) {
                    LbSample o;
                    float u=uniform(),r=uniform(),l=uniform(),m=uniform();
                    if (!lbs_wave_sample(&p,mode,lb_v(-a,-b,z),u,r,l,m,k,rgb,&o)) continue;
                    float t=o.wi.z-(a*o.wi.x+b*o.wi.y)/(1+z);
                    float X=o.wi.x+a*t, Y=o.wi.y+b*t;
                    float light=(fabsf(X)<.52f && Y>.25f && Y<.8f && o.wi.z*z-a*o.wi.x-b*o.wi.y>0)
                                ? 5 : .16f+.12f*Y;
                    for (int i=0;i<3;i++) color[i]+=light*o.weight[i]/128;
                }
                for (int i=0;i<3;i++) fputc((int)(255*sqrtf(color[i]/(1+color[i]))),image);
            }
        }
        for (int j=0;j<3;j++) {
            float mu = j==0 ? 1 : j==1 ? .5f : .01f;
            LbV v = lb_v(sqrtf(1-mu*mu),0,mu);
            float d[3], f[3], ref[3];
            LbsWaveCache cache; memset(&cache,0,sizeof cache);
            lbs_wave_terms(&p,w,v,lb_v(-v.x,0,mu),nm,NULL,d,&cache);
            double sum=0,sq=0,quad=d[1];
            int n=100000;
            for (int i=0;i<n;i++) {
                LbSample o;
                float a=uniform(),b=uniform(),c=uniform(),e=uniform();
                if (lbs_wave_sample(&p,w,v,a,b,c,e,i,nm,&o)) {
                    assert(isfinite(o.weight[1]) && o.weight[1]>=0);
                    sum+=o.weight[1]; sq+=o.weight[1]*o.weight[1];
                }
                float z=(i+.5f)/n, r=sqrtf(1-z*z);
                LbV l=lb_v(r*cos(i*2.399963229728653),r*sin(i*2.399963229728653),z);
                lbs_wave_eval(&p,w,v,l,nm,f);
                quad+=2*LB_PI*f[1]/n;
                if (!skin && i%1000==0) {
                    double t=(v.x+l.x)*(v.x+l.x)+l.y*l.y;
                    double dot=.5*sqrt(t+(mu+z)*(mu+z));
                    double k=2*3.141592653589793*27/550, r=1000./550;
                    double raw=(.8+.2*pow(1-dot,5))*(-expm1(-pow(k*(mu+z),2)));
                    double residual=1-(.8+.2*pow(1-z,5))*exp(-pow(2*k*z,2));
                    double expected=fmin(raw,fmin(1-d[1],residual))*r*r*z/
                                    (3.141592653589793*pow(1+r*r*t,2));
                    assert(fabs(f[1]-expected)<1e-5);
                }
                if (i%1000==0) {
                    float rev[3];
                    lbs_wave_eval(&p,w,l,v,nm,rev);
                    assert(fabs(f[1]*mu-rev[1]*z)<1e-5);
                    LbsWave off={0};
                    float pdf=lbs_eval(&p,v,l,nm,ref);
                    assert(pdf==lbs_wave_eval(&p,off,v,l,nm,f) && f[1]==ref[1]);
                }
            }
            double mean=sum/n, se=sqrt((sq/n-mean*mean)/n);
            printf("%d %.3f quad %.7f sample %.7f se %.7f\n",skin,mu,quad,mean,se);
            assert(quad<=1.000001 && fabs(mean-quad)<5*se+.0001);
        }
    }
    if (image) fclose(image);
}
