/* Test-only access to the existing normal-view VNDF sampler and NDF. */
#include "bsdf.c"
void ggx_half_measure_probe(float alpha,float u1,float u2,double *out) {
    v3 h=sample_conductor_vndf(v3_make(0,0,1),alpha,alpha,u1,u2);
    out[0]=h.x;out[1]=h.y;out[2]=h.z;
    out[3]=ggx_D(h.z,alpha);out[4]=ggx_G(1.0f,h.z,alpha);
}
