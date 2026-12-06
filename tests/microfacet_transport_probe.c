/* Test-only access to the existing rough-transmission evaluator. */
#include "bsdf.c"
#include <string.h>

void microfacet_transport_probe(float eta,float alpha,const double *view,const double *light,double *out) {
    OpenPBRParams p; Layers layers;
    memset(&p,0,sizeof(p)); memset(&layers,0,sizeof(layers));
    p.transmission_depth=1.0f;
    layers.openpbr_base=1;layers.glass_w=1.0f;layers.alpha=alpha;layers.pg=1.0f;
    v3 n=v3_make(0,0,1),v=v3_make((float)view[0],(float)view[1],(float)view[2]);
    v3 l=v3_make((float)light[0],(float)light[1],(float)light[2]);
    float pdf=0;v3 result=eval_rough_transmission(&p,&layers,n,v,l,eta,&pdf);
    out[0]=pdf;out[1]=result.x;out[2]=0;out[3]=0;
    if (pdf>0) {
        v3 hraw=v3_add(v,v3_scale(l,1.0f/eta));
        v3 h=v3_normalize(hraw);if(h.z<0)h=v3_neg(h);
        float c=v3_dot(v,h),a2=alpha*alpha;
        float g1=2*v.z/(v.z+sqrtf(a2+(1-a2)*v.z*v.z));
        float density=ggx_D(h.z,alpha)*g1*c/v.z;
        out[2]=(double)pdf/density;
        out[3]=(double)result.x*(-l.z)/pdf;
    }
}
float microfacet_transport_fresnel(float eta,float cosine) {return fresnel_dielectric(cosine,eta);}
