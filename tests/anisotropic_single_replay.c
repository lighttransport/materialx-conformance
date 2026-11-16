#include "verified_single_power.h"
#include "verified_anisotropic_single_program.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void){
 uint32_t f[34];unsigned rows=0,powers=0,proposals=0,uncertified=0;
 while(scanf("%"SCNu32,&f[0])==1){
  for(unsigned i=1;i<34;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);int flags=fetestexcept(FE_ALL_EXCEPT);
  uint32_t raw[5];mtlx_verified_anisotropic_power_sample(f,raw);
  for(unsigned i=0;i<5;++i)if(raw[i]!=f[13+i]){fprintf(stderr,"raw row %u field %u\n",rows,i);return 1;}
  MtlxVerifiedAnisotropicSinglePower p=mtlx_vf_anisotropic_single_power(f);
  if(p.valid!=f[18] || (p.valid&&(p.fresnel!=f[13]||p.reflection_mask!=f[14]||p.transmission_mask!=f[15]||
     p.raw_reflection!=f[16]||p.raw_transmission!=f[17]||p.budget!=f[19]||!p.allocation.valid||
     p.allocation.factor!=f[20]||p.allocation.reflection!=f[21]||p.allocation.transmission!=f[22]))) {
   fprintf(stderr,"power row %u\n",rows);return 1;
  }
  MtlxVerifiedAnisotropicSingleProposal q=mtlx_vf_anisotropic_single_proposal(f);
  if(q.valid!=f[23] || (q.valid&&(!q.power.valid||!q.kernel.valid||q.kernel.threshold!=f[24]||
     q.kernel.reflection_weight!=f[25]||q.kernel.transmission_weight!=f[26]||
     !q.reflection_bounds.valid||q.reflection_bounds.lower!=f[27]||q.reflection_bounds.upper!=f[28]||
     !q.transmission_bounds.valid||q.transmission_bounds.lower!=f[29]||q.transmission_bounds.upper!=f[30]))) {
   fprintf(stderr,"proposal row %u\n",rows);return 1;
  }
  const uint32_t words[]={0,0x80000000u,0xffffffffu};
  for(unsigned i=0;i<3;++i){
   MtlxVerifiedBranchEvent event=mtlx_vf_anisotropic_single_event(q,words[i]);
   if(event.valid!=q.valid || (event.valid&&(event.weight!=f[31+i]||event.reflected!=((words[i]>>8)<q.kernel.threshold))))return 1;
  }
  if(q.valid){
   uint32_t boundary=q.kernel.threshold<0x1000000u ? q.kernel.threshold<<8 : 0xffffffffu;
   uint32_t extra[]={1,255,256,boundary,boundary ? boundary-1 : 0};
   for(unsigned i=0;i<5;++i){MtlxVerifiedBranchEvent event=mtlx_vf_anisotropic_single_event(q,extra[i]);
    uint32_t weight=(extra[i]>>8)<q.kernel.threshold ? q.kernel.reflection_weight : q.kernel.transmission_weight;
    if(!event.valid || event.weight!=mtlx_vf_clamp_unit(weight))return 1;
   }
  }
  uint32_t swapped[13];for(unsigned i=0;i<13;++i)swapped[i]=f[i];
  swapped[0]=f[1];swapped[1]=f[0];
  for(unsigned i=4;i<13;i+=3){swapped[i]=f[i+1];swapped[i+1]=f[i];}
  uint32_t symmetry[5];mtlx_verified_anisotropic_power_sample(swapped,symmetry);
  for(unsigned i=0;i<5;++i)if(symmetry[i]!=raw[i])return 1;
  MtlxVerifiedAnisotropicSingleProposal permuted=mtlx_vf_anisotropic_single_proposal(swapped);
  if(permuted.valid!=q.valid || (q.valid&&(permuted.kernel.threshold!=q.kernel.threshold||
     permuted.kernel.reflection_weight!=q.kernel.reflection_weight||permuted.kernel.transmission_weight!=q.kernel.transmission_weight)))return 1;
  if(fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
  powers+=p.valid;proposals+=q.valid;uncertified+=p.valid&&!q.valid;++rows;
 }
 uint32_t values[13]={0x3e800000u,0x3f400000u,0x3f000000u,0x3f333333u,0,0,0x3f800000u,0,0,0x3f800000u,0,0,0x3f800000u};
 if(mtlx_vf_anisotropic_single_power(NULL).valid||mtlx_vf_anisotropic_single_proposal(NULL).valid)return 1;
 MtlxVerifiedAnisotropicSingleProposal q=mtlx_vf_anisotropic_single_proposal(values);
 if(!q.valid)return 1;
 const int modes[]={FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
 for(unsigned i=0;i<3;++i){if(fesetround(modes[i]))return 2;
  if(mtlx_vf_anisotropic_single_power(values).valid||mtlx_vf_anisotropic_single_proposal(values).valid||
     mtlx_vf_anisotropic_single_event(q,0).valid)return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
 unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);
 if(mtlx_vf_anisotropic_single_power(values).valid||mtlx_vf_anisotropic_single_proposal(values).valid||
    mtlx_vf_anisotropic_single_event(q,0).valid)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u prepared anisotropic rows, %u power allocations/%u certified proposals, %u explicit certificate failures; event/axis symmetry/FP guards\n",rows,powers,proposals,uncertified);
 return rows&&proposals?0:1;
}
