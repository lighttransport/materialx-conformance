// Run the exact cubin checked by check-lightbsdf-contraction.py.
#include <cuda.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(call) do { \
    CUresult status = (call); \
    if (status != CUDA_SUCCESS) { \
        fprintf(stderr, "%s failed (%d)\n", #call, (int)status); \
        exit(1); \
    } \
} while (0)

#include "spt_kernel.h"

enum { N = 1<<24, WIDTH = 4096 };

static CUdeviceptr buffer(size_t bytes) {
    CUdeviceptr p;
    CHECK(cuMemAlloc(&p, bytes));
    CHECK(cuMemsetD8(p, 0, bytes));
    return p;
}

static void launch(CUfunction f, unsigned n, void **args) {
    CHECK(cuLaunchKernel(f, (n+127)/128,1,1,128,1,1,0,NULL,args,NULL));
}

// Decide which turn contains the sample before rounding the addition.
static float reference(int k, int j) {
    int phase = 3*k + j*N;
    float x = k*0x1p-24f + j/3.0f;
    float nm = 380 + 400*(x - (phase >= 3*N));
    double ideal = 380 + 400.0*(phase % (3*N))/(3*N);
    if (!(fabs(nm-ideal) <= 0.0002)) exit(2);
    return nm;
}

static void check_path(CUdeviceptr paths, unsigned i, int k, unsigned pass, float weight) {
    SptPath p;
    CHECK(cuMemcpyDtoH(&p, paths+i*sizeof p, sizeof p));
    for (int j=0; j<4; ++j) {
        float expected = reference(k, j%3);
        if (p.sample != pass || p.lam[j] != expected || p.T[j] != (j==3 ? 0 : weight)) {
            fprintf(stderr,"pass %u/%u draw %d lane %d got %a expected %a weight %a\n",
                    p.sample, pass, k, j, p.lam[j], expected, p.T[j]);
            exit(1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    CUdevice dev;
    CUcontext ctx;
    CUmodule mod;
    CUfunction f[6];
    CHECK(cuInit(0));
    CHECK(cuDeviceGet(&dev,0));
    CHECK(cuDevicePrimaryCtxRetain(&ctx,dev));
    CHECK(cuCtxSetCurrent(ctx));
    CHECK(cuModuleLoad(&mod,argv[1]));
    for (int i=0;i<6;i++) CHECK(cuModuleGetFunction(f+i,mod,argv[i+2]));

    SptKScene s = {0};
    s.w=WIDTH; s.h=1; s.lb=1; s.spp=2;
    s.aimdir=1; s.per=2; s.has_sun=1; s.p_sun=1;
    // Empty aim CDF terminates particles immediately after wavelength setup.
    s.aim=(float *)buffer(6*sizeof(float));
    s.grid=(uint32_t *)buffer(2*sizeof(uint32_t));
    s.gridn=1;
    CUdeviceptr views=buffer(sizeof(SptView));
    s.views=(SptView *)views;
    s.cmf=(float *)buffer(3*SPT_NB*sizeof(float));
    CUdeviceptr paths=buffer(WIDTH*sizeof(SptPath)), rays=buffer(WIDTH*sizeof(SptRay));
    CUdeviceptr shadow=buffer(WIDTH*sizeof(SptShadow)), occ=buffer(WIDTH);
    CUdeviceptr xyz=buffer(3*sizeof(float)), bands=buffer(SPT_NBANDS*sizeof(float)), count=0;
    void *args[]={&s,&paths,&rays,&shadow,&occ,&xyz,&bands,&count};
    void *flush[]={&s,&xyz,&bands};

    // Find small launches with the two original draws and both neighbors.
    unsigned found=0;
    for (unsigned seed=0;seed<65536 && found!=63;seed++) {
        s.seed=seed;
        for (unsigned i=0;i<WIDTH;i++) {
            int k=(int)(spt_rnd(i,0,0,0,seed)*N);
            int bit=k<8000000 ? k-5592404 : k-11184809+3;
            if (bit<0 || bit>=6 || (found & (1u<<bit))) continue;
            if ((k<8000000) != (bit<3)) continue;
            launch(f[0],WIDTH,args);
            check_path(paths,i,k,0,4.f/3);
            launch(f[1],WIDTH,args);
            check_path(paths,i,(int)(spt_rnd(i,1,0,0,seed)*N),1,4.f/3);
            found |= 1u<<bit;
        }
    }
    if (found!=63) return 1;
    s.w=1;
    launch(f[2],1,args);
    check_path(paths,0,(int)(spt_rnd(0,SPT_LIGHT_PASS,0,0,s.seed)*N),SPT_LIGHT_PASS,4.f/3);
    launch(f[3],1,args);
    check_path(paths,0,(int)(spt_rnd(0,SPT_LIGHT_PASS+1,0,0,s.seed)*N),SPT_LIGHT_PASS+1,4.f/3);

    s.gather=1;
    for (int j=0;j<3;j++) for (int b=0;b<80;b++) for (int d=-2;d<=2;d++) {
        int k=(((3*b-80*j+240)%240)*(long long)N/240+d+N)%N;
        s.hero=k*0x1p-24f;
        launch(f[2],1,args);
        check_path(paths,0,k,SPT_LIGHT_PASS,4.f/3);
        launch(f[3],1,args);
        check_path(paths,0,k,SPT_LIGHT_PASS+1,4.f/3);
        launch(f[4],1,args);
        check_path(paths,0,k,SPT_VIEW_PASS,1);
        SptView v={0};
        v.info=1; v.sum[j]=1;
        CHECK(cuMemcpyHtoD(views,&v,sizeof v));
        CHECK(cuMemsetD32(bands,0,SPT_NBANDS));
        launch(f[5],1,flush);
        float bins[SPT_NBANDS];
        CHECK(cuMemcpyDtoH(bins,bands,sizeof bins));
        float nm=reference(k,j);
        int target=nm==780 ? 79 : (int)((nm-380)/5);
        for (int a=0;a<80;a++) if (bins[a]!=(a==target ? 20 : 0)) {
            fprintf(stderr,"draw %d lane %d bin %d expected target %d got %g\n",k,j,a,target,bins[a]);
            return 1;
        }
    }
    // Exercise off-grid heroes prepared by the host, including the seeds
    // closest to zero, both thirds and one. Keep the empty aim CDF.
    const unsigned seeds[] = {58645,53760,29721,61118,18974,49881};
    unsigned strata=0, near=0;
    for (unsigned a=0;a<6;a++) for (unsigned n=16;n<=64;n++) {
        SptKScene host={0};
        host.w=host.h=host.ncast=1;
        host.gather=1;
        host.seed=seeds[a];
        host.caustics=n;
        int64_t k=spt_hash4(0,SPT_VIEW_PASS ^ (host.seed<<16),0,0)>>8;
        int64_t turn=3LL*n*N;
        for (unsigned it=0;it<n;it++) {
            // Include every nearStrata case in addition to the original sweep.
            int close=0;
            for (int j=0;j<3;j++) {
                int64_t phase=3*(it*(int64_t)N+k)+j*(int64_t)n*N;
                if (llabs(phase-turn)*4000000<=turn) close=1;
            }
            if (close) ++near;
            else if (a>=4 || (n!=16 && n!=17 && n!=64)) continue;
            spt_light_iteration(&host,it);
            s.hero=host.hero;
            s.iter=it;
            for (int kernel=2;kernel<=4;kernel++) {
                launch(f[kernel],1,args);
                SptPath p;
                CHECK(cuMemcpyDtoH(&p,paths,sizeof p));
                for (int j=0;j<4;j++) if (p.lam[j]!=spt_third_nm(host.hero,j%3)) {
                    fprintf(stderr,"stratum %u/%u seed %u kernel %d lane %d differs\n",
                            it,host.iters,host.seed,kernel,j);
                    return 1;
                }
            }
            SptView v={0};
            v.info=1;
            float expected[SPT_NBANDS]={0};
            for (int j=0;j<3;j++) {
                v.sum[j]=(float)(1<<j);
                float nm=spt_third_nm(host.hero,j);
                expected[nm==780 ? 79 : (int)((nm-380)/5)] += 20*v.sum[j];
            }
            CHECK(cuMemcpyHtoD(views,&v,sizeof v));
            CHECK(cuMemsetD32(bands,0,SPT_NBANDS));
            launch(f[5],1,flush);
            float bins[SPT_NBANDS];
            CHECK(cuMemcpyDtoH(bins,bands,sizeof bins));
            for (int i=0;i<80;i++) if (bins[i]!=expected[i]) return 1;
            ++strata;
        }
    }
    if (near!=136) return 1;
    printf("%u host-prepared gathering strata matched (%u near seam)\n",strata,near);
    CHECK(cuModuleUnload(mod));
    CHECK(cuDevicePrimaryCtxRelease(dev));
    puts("6 camera seam draws, restarts and 1200 particle/view/flush probes passed");
}
