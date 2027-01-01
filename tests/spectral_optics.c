/* Prepared inputs and independent renderer outputs for Check/LightBsdfPacket.lean. */
#include <stdio.h>
#include <string.h>
#include "lightbsdf.h"

static void words(const float *row, size_t count) {
    for (size_t k = 0; k < count; ++k) {
        uint32_t u;
        memcpy(&u, &row[k], sizeof u);
        printf(" %u", (unsigned)u);
    }
    puts("");
}

int main(void) {
    for (int thin = 0; thin < 2; ++thin)
    for (int reciprocal = 0; reciprocal < 2; ++reciprocal)
    for (int glass = 0; glass < 2; ++glass) {
        LbParams p = {0};
        p.base_weight = .75f;
        p.base_metalness = .3f;
        p.transmission_weight = .35f;
        p.specular_weight = .8f;
        p.specular_ior = 1.5f;
        p.specular_roughness = .45f;
        p.coat_ior = 1.4f;
        p.coat_roughness = .3f;
        p.coat_weight = .6f;
        p.thin_walled = thin;
        for (int j = 0; j < 3; ++j) {
            p.base_color[j] = .2f + .25f*j;
            p.coat_color[j] = .9f;
            p.transmission_color[j] = 1;
        }
        LbState s;
        if (!lb_prepare(&p, lb_v(.6f,0,.8f), &s)) return 1;
        LbV wi = lb_normalize(lb_v(-.3f,.4f,.6f));
        LbV h = lb_normalize(lb_v(s.v.x+wi.x, s.v.y+wi.y, s.v.z+wi.z));
        float cos_h = lb_dot(s.v,h), out[3];
        float pdf = lb_eval_terms_mode(&s,wi,out,NULL,glass,reciprocal);
        LbWeights a = s.w, b = lb_weights(&p,wi.z);
        LbFilm film = lb_glass_film(&p,s.inside);
        for (int j = 0; j < 3; ++j) {
            float row[] = {p.base_metalness,p.transmission_weight,p.coat_weight,s.f0c,s.f0s,
                p.base_color[j],cos_h,wi.z/LB_PI,lb_visible_d(s.a,s.v,h),lb_visible_d(s.ac,s.v,h),
                lb_mask(s.a,s.v,wi.x,wi.y,wi.z),lb_mask(s.ac,s.v,wi.x,wi.y,wi.z),lb_iface(film,s.eta,cos_h),
                a.coat_through[j],a.diffuse[j],a.metal_comp[j],a.white_through,s.back,
                b.coat_through[j],b.diffuse[j],b.metal_comp[j],b.white_through,lb_iface(film,s.eta,wi.z),
                s.prob[LB_COAT],s.prob[LB_SPEC],s.prob[LB_GLASS],s.prob[LB_UP],out[j],pdf,
                s.v.x,s.v.y,s.v.z,wi.x,wi.y,wi.z,s.a,s.ac};
            printf("%d %d %d", thin, glass, reciprocal);
            words(row, sizeof row / sizeof *row);
        }
    }
    for (int mode = 0; mode < 4; ++mode) {
        LbParams p = {0};
        p.specular_ior = 1.5f;
        p.specular_roughness = .55f;
        p.base_metalness = .2f;
        p.transmission_weight = .8f;
        p.transmission_depth = mode == 1 ? 0 : 1;
        p.thin_walled = mode == 2;
        p.compensate = mode == 3;
        for (int j = 0; j < 3; ++j) p.transmission_color[j] = .25f*(j+1);
        LbState s;
        if (!lb_prepare(&p, lb_v(.6f,0,.8f), &s)) return 1;
        LbV wi = lb_normalize(lb_v(-.4f,.1f,-.9f));
        float e = p.thin_walled ? 1 : 1/s.eta;
        LbV h = lb_normalize(lb_v(s.v.x+e*wi.x, s.v.y+e*wi.y,
                                  s.v.z+(p.thin_walled ? -wi.z : e*wi.z)));
        if (h.z < 0) h = lb_v(-h.x,-h.y,-h.z);
        float voh = lb_dot(s.v,h), out[3];
        float pdf = lb_eval_terms_mode(&s,wi,out,NULL,1,0);
        for (int j = 0; j < 3; ++j) {
            float row[] = {p.base_metalness,p.transmission_weight,p.transmission_color[j],
                s.w.coat_through[j],s.w.white_through,s.back,s.eta,voh,lb_dot(wi,h),
                lb_visible_d(s.a,s.v,h),lb_mask(s.a,s.v,wi.x,wi.y,-wi.z),
                lb_iface(lb_glass_film(&p,s.inside),s.eta,voh),-wi.z/LB_PI,
                s.prob[LB_GLASS],s.prob[LB_DOWN],out[j],pdf};
            printf("%d", mode);
            words(row, sizeof row / sizeof *row);
        }
    }
    return 0;
}
