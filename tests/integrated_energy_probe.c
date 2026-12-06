/* Test-only access to the native layer decomposition. No renderer API changes.
 * Compiled against both source trees by integrated_energy_native.py. */
#include "bsdf.c"
#include <string.h>

/* rows: underlying diffuse, raw specular, uncoated substrate, coat,
 * full composition, base throughput, coat throughput. */
void energy_probe(int openpbr, int eon, int ms, float roughness, float metal,
                  float coat, float view, int n, const double *wi,
                  double *out) {
    OpenPBRParams p;
    memset(&p,0,sizeof(p));
    p.base_weight=1; p.base_color=v3_make(1,.6f,.2f);
    p.subsurface_color=p.base_color;
    p.specular_weight=1; p.specular_color=v3_splat(1);
    p.specular_ior=1.5f; p.specular_roughness=roughness;
    p.diffuse_model=eon ? MTLX_DIFFUSE_EON : MTLX_DIFFUSE_LAMBERT;
    p.diffuse_roughness=.7f; p.metalness=metal;
    p.coat_weight=coat; p.coat_color=v3_make(1,.9f,.8f);
    p.coat_roughness=.6f; p.coat_ior=1.5f; p.coat_darkening=.4f;
    p.openpbr_coat_remap=openpbr;
    p.transmission_color=v3_splat(1); p.opacity=1;
    v3 normal=v3_make(0,0,1), wo=v3_make(sqrtf(1-view*view),0,view);
    Layers full=extract(&p), sub=full, bare;
    sub.coat_w=0; sub.coat_darkening=0;
    /* Preserve the extracted coat-remapped substrate roughness and IOR. */
    bare=sub; bare.diffuse_F0=v3_splat(0); bare.diffuse_F90=0;
    bare.openpbr_base=0;
#ifdef ENERGY_HAS_DIELECTRIC_MS
    bsdf_set_dielectric_multiscatter(ms);
#else
    (void)ms;
#endif
    for (int j=0;j<n;j++) {
        v3 w=v3_make((float)wi[3*j],(float)wi[3*j+1],(float)wi[3*j+2]);
        v3 df,sp,db,sb,du,su; float pdf;
        v3 total=eval_reflection_split(&full,normal,wo,w,&pdf,&df,&sp);
        v3 substrate=eval_reflection_split(&sub,normal,wo,w,&pdf,&db,&sb);
        eval_reflection_split(&bare,normal,wo,w,&pdf,&du,&su);
        float comp; v3 ca;
        v3 ct=coat_substrate_attenuation(&full,view,&comp,&ca);
        v3 h=v3_normalize(v3_add(wo,w));
        float nh=h.z, vh=v3_dot(wo,h);
        float fc=full.coat_w*fresnel_schlick_s(vh,full.coat_f0);
        if (full.openpbr)
            fc=(float)(full.coat_w*materialx_conductor_fresnel(vh,full.coat_ior,0));
        v3 coat_response=v3_splat(fc*ggx_D(nh,full.coat_alpha)*
            ggx_G(view,w.z,full.coat_alpha)*comp/(4*view*w.z));
        v3 public_total=bsdf_eval(&p,normal,wo,w,&pdf);
        if (fabsf(public_total.x-total.x)>2e-5f || fabsf(public_total.y-total.y)>2e-5f ||
            fabsf(public_total.z-total.z)>2e-5f) total=v3_splat(NAN);
        v3 t=v3_make(du.x>1e-10f ? db.x/du.x : 0,
                    du.y>1e-10f ? db.y/du.y : 0,
                    du.z>1e-10f ? db.z/du.z : 0);
        v3 rows[]={du,sb,substrate,coat_response,total,t,ct};
        for(int k=0;k<7;k++) {
            out[j*21+k*3]=rows[k].x;
            out[j*21+k*3+1]=rows[k].y;
            out[j*21+k*3+2]=rows[k].z;
        }
    }
}
