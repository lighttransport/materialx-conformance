#include "verified_direction.h"
#include <stdio.h>
#include <fenv.h>
#include <stdint.h>
#include <assert.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static uint32_t read_word(void){unsigned x;assert(scanf("%u",&x)==1);return (uint32_t)x;}
static void eq(uint32_t x){assert(x==read_word());}
static void vec(MtlxVerifiedBitVec3 v){eq(v.x);eq(v.y);eq(v.z);}
int main(void){
 unsigned rows=0,accepted=0;unsigned first;
 while(scanf("%u",&first)==1){
  uint32_t ax=first,ay=read_word(),eta=read_word();
  MtlxVerifiedBitVec3 v={read_word(),read_word(),read_word()},h={read_word(),read_word(),read_word()};
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);
  MtlxVerifiedAnisotropicLocalProposal p=mtlx_vf_anisotropic_local_proposal(ax,ay,eta,v,h);
  eq(p.valid);
  if(p.valid){
   accepted++;vec(p.reflection.direction);vec(p.transmission.direction);
   for(unsigned i=0;i<13;++i)eq(p.scalars[i]);
   eq(p.power.kernel.threshold);eq(p.power.kernel.reflection_weight);eq(p.power.kernel.transmission_weight);
   const uint32_t words[3]={0,UINT32_C(0x80000000),UINT32_C(0xffffffff)};
   for(unsigned i=0;i<3;++i){MtlxVerifiedScatter s=mtlx_vf_anisotropic_local_sample(p,words[i]);assert(s.valid);vec(s.direction);eq(s.weight);assert(s.weight<=UINT32_C(0x3f800000));}
   assert(fesetround(FE_DOWNWARD)==0);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);assert(fesetround(FE_TONEAREST)==0);
#if defined(__SSE__)
   unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);_mm_setcsr(csr);
#endif
  }else{assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);}
  assert((fetestexcept(FE_DIVBYZERO|FE_INEXACT)&(FE_DIVBYZERO|FE_INEXACT))==(FE_DIVBYZERO|FE_INEXACT));rows++;
 }
 assert(accepted>10 && accepted<rows);printf("local geometry: %u rows, %u certified\n",rows,accepted);return 0;
}
