#include "verified_direction.h"
#include "verified_float.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static int compare(MtlxVerifiedBranchKernel out,unsigned valid,uint32_t k,uint32_t wr,uint32_t wt) {
 return out.valid==valid && (!valid || (out.threshold==k && out.reflection_weight==wr && out.transmission_weight==wt));
}
static int boundaries(MtlxVerifiedBranchKernel kernel) {
 uint64_t boundary=(uint64_t)kernel.threshold<<8;
 uint64_t words[]={0,UINT32_MAX,boundary,boundary ? boundary-1 : 0,boundary+255};
 for(unsigned j=0;j<5;++j) {
  if(words[j]>UINT32_MAX)continue;
  uint32_t word=(uint32_t)words[j];unsigned reflected=(word>>8)<kernel.threshold;
  MtlxVerifiedBranchEvent e=mtlx_vf_branch_event(kernel,word);
  if(!e.valid || e.reflected!=reflected || e.weight!=(reflected ? kernel.reflection_weight : kernel.transmission_weight))return 0;
 }
 return 1;
}
int main(void) {
 char tag;unsigned count=0,physical=0,accepted=0,valid;uint32_t r,t,k,wr,wt;
 while(scanf(" %c",&tag)==1) {
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
  if(tag=='K') {
   if(scanf("%"SCNu32" %"SCNu32" %u %"SCNu32" %"SCNu32" %"SCNu32,&r,&t,&valid,&k,&wr,&wt)!=6)return 2;
   MtlxVerifiedBranchKernel out=mtlx_vf_branch_kernel(r,t);
   if(!compare(out,valid,k,wr,wt) || (valid && !boundaries(out))) {fprintf(stderr,"kernel row %u\n",count);return 1;}
   accepted+=valid;++count;
  } else if(tag=='E') {
   uint32_t f,a,eta,az,rad,branch,weight,budget;unsigned reflected;
   if(scanf("%"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %u %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %u %"SCNu32,&f,&a,&eta,&az,&rad,&branch,&valid,&k,&wr,&wt,&weight,&reflected,&budget)!=13)return 2;
   MtlxVerifiedBranchKernel out=mtlx_vf_ndf24_branch_kernel(f,a,eta,az,rad);
   MtlxVerifiedBranchEvent e=mtlx_vf_ndf24_branch_event(f,a,eta,az,rad,branch);
   if(!compare(out,valid,k,wr,wt) || e.valid!=valid || e.weight!=weight || (valid && (e.reflected!=reflected || !boundaries(out)))) {fprintf(stderr,"event row %u\n",physical);return 1;}
   ++physical;
  } else return 2;
  if(fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
 }
 if(!feof(stdin) || count!=652 || physical!=396 || accepted<200)return 2;
 const uint32_t thresholds[]={0,1,8388608,16777215,16777216};
 for(unsigned n=0;n<5;++n) {
  MtlxVerifiedBranchKernel kernel={thresholds[n],0x3f000000u,0x3f800000u,1};
  uint32_t reflected=0;
  for(uint32_t i=0;i<16777216;++i) {
   MtlxVerifiedBranchEvent e=mtlx_vf_branch_event(kernel,i<<8);
   if(!e.valid || e.reflected!=(i<thresholds[n]) || e.weight!=(i<thresholds[n] ? 0x3f000000u : 0x3f800000u))return 1;
   reflected+=e.reflected;
  }
  if(reflected!=thresholds[n])return 1;
 }
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 for(unsigned j=0;j<3;++j) {
  if(fesetround(modes[j]))return 2;
  MtlxVerifiedBranchKernel kernel={1,0x3f800000u,0x3f800000u,1};
  if(mtlx_vf_branch_kernel(0x3f000000u,0x3f000000u).valid || mtlx_vf_branch_event(kernel,0).valid || fegetround()!=modes[j])return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
 const unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);const unsigned unsupported=_mm_getcsr();
 if(mtlx_vf_branch_kernel(0x3f000000u,0x3f000000u).valid || _mm_getcsr()!=unsupported)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u kernel rows (%u accepted), %u physical events; five exhaustive 24-bit grids, thresholds and FP guards\n",count,accepted,physical);return 0;
}
