/* EXT-006 with two correlation lengths, called by scripts/compare-lightbsdf-wave-brushed-surface.py
 * as a shared library: value * cos of an all-order pure metal for n incoming directions, x along
 * the first length. */
#include <string.h>
#include "lightbsdf_wave.h"

static void metal_eval(float f0, float h, float l, float lv, float hf, float lf, float nm, const float *v,
                       const float *wi, int n, float *value) {
    LbsParams p;
    memset(&p, 0, sizeof p);
    p.base_weight = p.base_metalness = p.specular_weight = 1;
    p.specular_roughness = .3f; p.specular_ior = 1.5f;
    sp_s8_flat(f0, p.base_color);
    lbs_prepare(&p);
    LbsWave w;
    memset(&w, 0, sizeof w);
    w.wave_weight = w.all_orders = 1; w.height_rms_nm = h;
    w.correlation_length_nm = l; w.correlation_length_v_nm = lv;
    w.fine_height_rms_nm = hf; w.fine_correlation_length_nm = lf;
    const float lanes[3] = {nm, nm, nm};
    #pragma omp parallel for
    for (int i = 0; i < n; i++) {
        float o[3];
        lbs_wave_eval(&p, w, lb_v(v[0], v[1], v[2]), lb_v(wi[3*i], wi[3*i+1], wi[3*i+2]), lanes, o);
        value[i] = o[0];
    }
}

void brushed_eval(float f0, float h, float l, float lv, float nm, const float *v, const float *wi, int n,
                  float *value) {
    metal_eval(f0, h, l, lv, 0, 0, nm, v, wi, n, value);
}
/* An isotropic surface with a second, finer height field. */
void two_scale_eval(float f0, float h, float l, float hf, float lf, float nm, const float *v, const float *wi, int n,
                    float *value) {
    metal_eval(f0, h, l, l, hf, lf, nm, v, wi, n, value);
}

/* The ordinary GGX metal of the same LightBSDF, for comparison. */
void ggx_eval(float f0, float roughness, const float *v, const float *wi, int n, float *value) {
    LbsParams p;
    memset(&p, 0, sizeof p);
    p.base_weight = p.base_metalness = p.specular_weight = 1;
    p.specular_roughness = roughness; p.specular_ior = 1.5f;
    sp_s8_flat(f0, p.base_color);
    lbs_prepare(&p);
    LbsWave w;
    memset(&w, 0, sizeof w);
    const float lanes[3] = {550, 550, 550};
    for (int i = 0; i < n; i++) {
        float o[3];
        lbs_wave_eval(&p, w, lb_v(v[0], v[1], v[2]), lb_v(wi[3*i], wi[3*i+1], wi[3*i+2]), lanes, o);
        value[i] = o[0];
    }
}
