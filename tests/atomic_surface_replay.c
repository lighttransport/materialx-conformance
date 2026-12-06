#include "verified_direction.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static int surface_equal(MtlxVerifiedWorldSurfacePacket p,const uint32_t *f) {
 return p.valid==f[0] && (!p.valid || (p.scatter.valid && p.scatter.direction.x==f[1] && p.scatter.direction.y==f[2] &&
  p.scatter.direction.z==f[3] && p.scatter.weight==f[4] && p.scatter.kind==f[5] && p.density==f[6] && p.cosine==f[7] &&
  p.coefficient==f[8] && p.power==f[9] && p.atomic==f[10]));
}
int main(void) {
 char tag;unsigned generic=0,physical=0,accepted=0,recovered=0,remaining=0;
 while(scanf(" %c",&tag)==1) {
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
  if(tag=='G') {
   uint32_t f[14];for(unsigned i=0;i<14;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   MtlxVerifiedBranchKernel k=mtlx_vf_branch_kernel(f[0],f[1]);
   if(k.valid!=f[5] || (k.valid && (k.threshold!=f[6] || k.reflection_weight!=f[7] || k.transmission_weight!=f[8])))return 1;
   MtlxVerifiedAtomicBranchPacket p=mtlx_vf_atomic_branch_packet(f[0],f[1],f[2],f[3],f[4]);
   if(p.valid!=f[9] || (p.valid && (!p.kernel.valid || p.kernel.threshold!=f[6] || p.kernel.reflection_weight!=f[7] ||
      p.kernel.transmission_weight!=f[8] || p.reflected!=f[10] || p.mass!=f[11] || !p.pair.valid || p.pair.bsdf!=f[12] || p.pair.power!=f[13]))) {
    fprintf(stderr,"generic atomic row %u\n",generic);return 1;
   }
   accepted+=p.valid;++generic;
  } else if(tag=='C') {
   uint32_t f[32];for(unsigned i=0;i<32;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   MtlxVerifiedBitVec3 n={f[3],f[4],f[5]};
   MtlxVerifiedSharedAllocation a=mtlx_vf_collapsed_allocation(f[0],f[1],f[2]);
   if(a.valid!=f[10] || (a.valid && (a.factor!=f[11] || a.reflection!=f[12] || a.transmission!=f[13])))return 1;
   MtlxVerifiedBranchKernel k={0};if(a.valid)k=mtlx_vf_branch_kernel(a.reflection,a.transmission);
   if(k.valid!=f[14] || (k.valid && (k.threshold!=f[15] || k.reflection_weight!=f[16] || k.transmission_weight!=f[17])))return 1;
   MtlxVerifiedScatter old=mtlx_vf_ndf24_world_scatter(f[0],f[1],f[2],n,f[6],f[7],f[8]);
   MtlxVerifiedWorldSurfacePacket previous=mtlx_vf_ndf24_world_surface_packet(f[0],f[1],f[2],n,f[6],f[7],f[8],f[9]);
   if(old.valid!=f[18] || (old.valid && old.weight!=f[19]) || previous.valid!=f[20])return 1;
   MtlxVerifiedWorldSurfacePacket p=mtlx_vf_ndf24_quantized_surface_packet(f[0],f[1],f[2],n,f[6],f[7],f[8],f[9]);
   if(!surface_equal(p,&f[21])){fprintf(stderr,"physical atomic row %u\n",physical);return 1;}
   if(p.valid && p.atomic && f[2]!=0x3f800000u) {
    MtlxVerifiedWorldSurfacePacket direct=mtlx_vf_collapsed_world_surface(f[0],f[1],f[2],n,f[8],f[9]);
    if(!surface_equal(direct,&f[21]))return 1;
    const uint32_t words[]={0,1,255,256,0x7fffffff,0x80000000,0xffffff00,0xffffffff};
    for(unsigned j=0;j<8;++j) {
     MtlxVerifiedWorldSurfacePacket q=mtlx_vf_ndf24_quantized_surface_packet(f[0],f[1],f[2],n,words[j],words[7-j],f[8],f[9]);
     if(!surface_equal(q,&f[21]))return 1;
    }
   }
   remaining+=!p.valid && old.valid && (old.weight&0x7fffffffu)!=0;
   recovered+=p.valid && !previous.valid && old.valid && (old.weight&0x7fffffffu)!=0;
   accepted+=p.valid;++physical;
  } else return 2;
  if(fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
 }
 const MtlxVerifiedBitVec3 n={0,0,0x3f800000u};
 int modes[]={FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
 for(unsigned i=0;i<3;++i) {
  if(fesetround(modes[i]))return 2;
  if(mtlx_vf_atomic_branch_packet(0x3f000000u,0x3f000000u,0x3f000000u,0,0).valid ||
     mtlx_vf_ndf24_quantized_surface_packet(0x3f800000u,1,0x3f000000u,n,0,0,0,0).valid)return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
 if(mtlx_vf_atomic_branch_packet(0,0,0x3f800000u,0,2).valid ||
    mtlx_vf_ndf24_quantized_surface_packet(0,1,0x3f000000u,n,0,0,0,2).valid)return 1;
#if defined(__SSE__)
 unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);
 if(mtlx_vf_atomic_branch_packet(0x3f000000u,0x3f000000u,0x3f000000u,0,0).valid ||
    mtlx_vf_ndf24_quantized_surface_packet(0x3f800000u,1,0x3f000000u,n,0,0,0,0).valid)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u generic/%u physical atomic rows, %u accepted, %u recovered/%u remaining positive-parent rejections; word independence and FP guards\n",generic,physical,accepted,recovered,remaining);
 return generic && physical && recovered ? 0 : 1;
}
