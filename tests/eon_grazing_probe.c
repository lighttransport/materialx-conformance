/* Test-only endpoint access; public BRDFs deliberately reject tangent views. */
#include "bsdf.c"
void eon_grazing_probe(float sigma, float view, int n, const double *wi,
                      const double *weights, double *out) {
    v3 rho=v3_make(.2f,.6f,1.f), wo=v3_make(sqrtf(1-view*view),0,view);
    double a=1/(1+(0.5-2/(3*3.14159265358979323846))*sigma);
    out[0]=eon_directional(view,sigma,a);
    out[1]=out[2]=out[3]=0;
    for(int j=0;j<n;j++) {
        v3 w=v3_make((float)wi[j*3],(float)wi[j*3+1],(float)wi[j*3+2]);
        v3 f=eon_diffuse(rho,sigma,view,w.z,v3_dot(wo,w));
        out[1]+=weights[j]*f.x; out[2]+=weights[j]*f.y; out[3]+=weights[j]*f.z;
    }
}
