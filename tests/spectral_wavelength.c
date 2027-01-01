// Compare mtlxrender's wavelength sampler with the GLSL scene-table path.
#include "wavelength_sampler.h"
#include "lightbsdf_spectral.h"
#include <stdio.h>
#include <string.h>

enum { LANES = 3*1212, ROWS = LANES+401+240 };
extern int dispatch(const float in[][4], float out[][4], int rows);

int main(void) {
    static float data[ROWS][4], result[ROWS][4];
    float light[400];
    for (int i=0;i<400;i++) light[i] = i==177 ? 100 : 0.01f*(i%17);
    for (int mode=0;mode<2;mode++) {
        WlSampler w;
        wl_build(&w,light,mode);
        double sum=0;
        for (int i=0;i<400;i++) {
            sum+=w.pdf[i];
            // Check sceneMass_weight on every prepared cell, including
            // those never hit by the boundary probes. Compare in double.
            float mass=w.cdf[i+1]-w.cdf[i];
            if (!(8000.0*fabs((double)mass-w.pdf[i])<=w.pdf[i])) {
                fprintf(stderr,"cell %d mass %a pdf %a exceeds relative bound\n",i,mass,w.pdf[i]);
                return 1;
            }
            if (!(w.pdf[i]>=0.0005f && w.cdf[i]<w.cdf[i+1])) return 1;
        }
        if (!(fabs(sum-1)<1e-7 && w.cdf[0]==0 && w.cdf[400]==1)) return 1;
        memcpy(data,w.cdf,sizeof w.cdf);
        memcpy((char *)data+401*sizeof(float),light,sizeof light);
        data[200][1]=1;
        for (int i=0;i<1212;i++) {
            static const float seam[][3]={
                {11184810.f/16777216,0,1},{5592405.f/16777216,0,1},{0,0,1},{1,0,1},
                {11184811.f/16777216,0,1},{5592406.f/16777216,0,1},
                {0x1.fffffep-1f,15,16},{0x1.fffffep-1f,0,3},{0x1.fffffep-1f,1,3},
                {0,1,3},{0,2,3},{5592405.f/16777216,5,16}};
            if (i>=1200) {
                memcpy(data[201+i],seam[i-1200],sizeof seam[0]);
                continue;
            }
            data[201+i][2]=1;
            float t=w.cdf[(i/3)%400];
            data[201+i][0]=i%3==0 ? t : nextafterf(t,i%3==1 ? 0.f : 1.f);
        }
        LbsParams p={0};
        _Static_assert(sizeof p == 84*sizeof(float), "GLSL parameter layout");
        p.base_weight=1;
        p.base_color[0]=0.8f;
        p.specular_ior=p.coat_ior=1.5f;
        p.specular_roughness=0.5f;
        p.fluor_yield=mode ? 0.75f : 0;
        p.fluor_excitation[0]=0.5f;
        p.fluor_emission[0]=0.6f;
        p.fluor_emission[1]=-0.4f;
        lbs_prepare(&p);
        memcpy((char *)data+8192*sizeof(float), &p, sizeof p);
        if (!dispatch(data,result,ROWS)) return 1;
        double maxRel=0;
        for (int i=0;i<1212;i++) {
            float nm[3],pdf[3], *row=data[201+i];
            float u=sp_stratum((unsigned)row[1],(unsigned)row[2],row[0]);
            double ideal=(row[1]+fmin(row[0],0x1.fffffep-1))/row[2];
            wl_hero(&w,u,nm,pdf);
            for (int j=0;j<3;j++) {
                float *r=result[3*i+j];
                float f=sp_phase(u,j);
                double x=ideal+j/3.0;
                if (!(fabs(f-(x-floor(x)))<0.0000004)) return 1;
                int c=0;
                while (c<399 && w.cdf[c+1]<=f) ++c;
                double rel=fabs((double)r[1]/pdf[j]-1);
                if (rel>maxRel) maxRel=rel;
                int cell=(int)(nm[j]-380);
                if (cell!=c || wl_pdf(&w,nm[j])!=pdf[j]) return 1;
                if (!(380+c<=r[0] && r[0]<381+c && fabs(r[0]-nm[j])<=0.0001 && r[1]==w.cdf[c+1]-w.cdf[c] &&
                      rel<=1.0/8000 && r[2]==light[cell] && fabs(3*r[3]*pdf[j]-1)<0.00013)) {
                    fprintf(stderr,"mode %d u %a lane %d CPU %a/%a GPU %a/%a illum %g/%g\n",
                            mode,u,j,nm[j],pdf[j],r[0],r[1],light[cell],r[2]);
                    return 1;
                }
            }
        }
        double mass=0, energy=0;
        LbV n={0,0,1};
        for (int i=0;i<=400;i++) {
            float nm=380.5f+i;
            float *r=result[LANES+i];
            if (!(r[0]>=0 && r[1]>=0 &&
                  fabs(r[0]-lbs_fluor_emission(&p,nm))<1e-7 &&
                  fabs(r[1]-lbs_fluor_kernel(&p,n,n,450.5f,nm))<1e-7)) return 1;
            if (r[2]!=w.cdf[i] || r[3]!=light[i<400 ? i : 399]) return 1;
            mass+=r[0];
            energy+=r[1];
        }
        printf("importance %d: %d lanes, worst relative PDF difference %.9g, emission %.9g, kernel %.9g\n",
               mode,LANES,maxRel,mass,energy);
        // The available diffuse lobe includes the renderer's layer losses.
        // Integrating over emission cells must recover yield * absorption * lobe.
        float incident[3]={450.5f,450.5f,450.5f};
        LbParams q;
        LbState state;
        lbs_lane_params(&p,incident,&q);
        if (!lb_prepare(&q,n,&state)) return 1;
        double lobe=lbs_lobe_cos(&p,1,&state,n,incident[0],0);
        // With flat excitation and diffuse colour, each five-nm cell has
        // probability 1/80. Check the draw, PDF and reconstructed kernel.
        for (int i=0;i<240;i++) {
            float *r=result[LANES+401+i];
            if (!mode) {
                if (r[3]!=0 || r[1]!=0) return 1;
                continue;
            }
            int lo=380+5*(i/3);
            float expected=i%3==2 ? nextafterf(lo+5,0) : lo+2.5f*(i%3);
            if (!(r[3]==1 && r[0]==expected && fabs(r[2]-1/3.141592653589793)<1e-6 &&
                  fabs(r[1]*r[2]/400-energy)<1e-5)) {
                fprintf(stderr,"fluorescence probe %d nm %g expected %g weight %g pdf %g\n",
                        i,r[0],expected,r[1],r[2]);
                return 1;
            }
        }
        // The shader selects D65 at and below 0.5, using the clamped cell midpoint.
        data[200][1]=mode ? 0.5f : 0.f;
        if (!dispatch(data,result,ROWS)) return 1;
        for (int i=0;i<=400;i++) {
            double expected=sp_d65(380.5f+(i<400 ? i : 399))*0.010112033464;
            if (!(fabs(result[LANES+i][3]-expected)<=2e-7)) return 1;
        }
        puts("scene binding: 401 CDF words, 400 light cells, upper clamp and D65 passed");
        if (!(lobe>0 && fabs(mass-1)<1e-5 &&
              fabs(energy-p.fluor_yield*0.5*lobe)<1e-5)) return 1;
    }
}
