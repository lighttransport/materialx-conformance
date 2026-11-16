/* Test-only raw single-scatter reflection components and actual native BTDF.
 * This is not the fitted/compensated default OpenPBR reflection closure. */
#include "bsdf.c"
#include <string.h>
void ggx_joint_angular_probe(float alpha,float eta,int n,const double *r,const double *z,double *out) {
    OpenPBRParams p;Layers l;memset(&p,0,sizeof(p));memset(&l,0,sizeof(l));
    p.transmission_depth=1;l.openpbr_base=1;l.glass_w=1;l.alpha=alpha;l.pg=1;
    v3 normal=v3_make(0,0,1),view=normal;
    for(int i=0;i<n;++i) {
        float cr=(float)r[i],ct=(float)z[i],c=sqrtf((1+cr)*.5f);
        float fr=ggx_D(c,alpha)*fresnel_dielectric(c,eta)*ggx_G(1,cr,alpha)/(4*cr);
        v3 w=v3_make(sqrtf(fmaxf(0,1-ct*ct)),0,-ct);float pdf;
        v3 ft=eval_rough_transmission(&p,&l,normal,view,w,eta,&pdf);
        out[2*i]=2.0*3.14159265358979323846*(double)cr*fr;
        out[2*i+1]=2.0*3.14159265358979323846*(double)ct*ft.x;
    }
}
