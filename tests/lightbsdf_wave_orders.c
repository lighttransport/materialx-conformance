/* EXT-006 first-order against all-order diffraction, called by
 * scripts/sweep-lightbsdf-wave-orders.py as a shared library. Pure metal. */
#include <string.h>
#include "lightbsdf_wave.h"

static void surface(LbsParams *p, float f0) {
    memset(p,0,sizeof *p);
    p->base_weight = p->base_metalness = p->specular_weight = 1;
    p->specular_roughness = .3f; p->specular_ior = 1.5f;
    sp_s8_flat(f0,p->base_color);
    lbs_prepare(p);
}
static LbV dir(const float *d) { return lb_v(d[0],d[1],d[2]); }

/* A second, finer height field for the calls that follow; 0 = none. */
static float fine_h, fine_l;
void wave_fine(float h, float l) { fine_h = h; fine_l = l; }

/* value * cos and pdf for n incoming directions; returns the mirror mass. */
float wave_eval(float f0, float h, float l, float nm, float orders, const float *v,
                const float *wi, int n, float *value, float *pdf) {
    LbsParams p; surface(&p,f0);
    LbsWave w = {1,h,l,0,0,0,orders};
    w.fine_height_rms_nm = fine_h; w.fine_correlation_length_nm = fine_l;
    float lanes[3] = {nm,nm,nm}, d[3];
    #pragma omp parallel for
    for (int i=0;i<n;i++) {
        float o[3];
        pdf[i] = lbs_wave_eval(&p,w,dir(v),dir(wi+3*i),lanes,o);
        value[i] = o[0];
    }
    LbsWaveCache cache; memset(&cache,0,sizeof cache);
    lbs_wave_terms(&p,w,dir(v),lb_v(-v[0],-v[1],v[2]),lanes,NULL,d,&cache);
    return d[0];
}

static double uni(uint64_t *s) {
    uint64_t z = (*s += 0x9E3779B97F4A7C15ull);
    z = (z^(z>>30))*0xBF58476D1CE4E5B9ull; z = (z^(z>>27))*0x94D049BB133111EBull;
    return (double)((z^(z>>31))>>40)*0x1p-24;
}
/* Mean, standard error and largest weight of n samples. */
void wave_sample(float f0, float h, float l, float nm, float orders, const float *v, int n,
                 double out[3]) {
    LbsParams p; surface(&p,f0);
    LbsWave w = {1,h,l,0,0,0,orders};
    w.fine_height_rms_nm = fine_h; w.fine_correlation_length_nm = fine_l;
    float lanes[3] = {nm,nm,nm};
    double sum = 0, sq = 0, big = 0;
    #pragma omp parallel for reduction(+:sum,sq) reduction(max:big)
    for (int i=0;i<n;i++) {
        uint64_t s = (uint64_t)i*1000003u+17;
        LbSample o;
        float a=uni(&s),b=uni(&s),c=uni(&s),e=uni(&s);
        if (!lbs_wave_sample(&p,w,dir(v),a,b,c,e,i,lanes,&o)) continue;
        double x = o.weight[0];
        sum += x; sq += x*x; big = fmax(big,x);
    }
    out[0] = sum/n; out[1] = sqrt(fmax(0,sq/n-out[0]*out[0])/n); out[2] = big;
}
