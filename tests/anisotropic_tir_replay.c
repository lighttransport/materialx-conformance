#include "verified_direction.h"
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static uint32_t read_word(void){unsigned x;assert(scanf("%u",&x)==1);return (uint32_t)x;}
static void eq(uint32_t x){assert(x==read_word());}
static void vec(MtlxVerifiedBitVec3 v){eq(v.x);eq(v.y);eq(v.z);}
static void same_vec(MtlxVerifiedBitVec3 a,MtlxVerifiedBitVec3 b){assert(a.x==b.x && a.y==b.y && a.z==b.z);}
int main(void){
 unsigned first,rows=0,accepted=0,recovered=0,preserved=0;
 while(scanf("%u",&first)==1){
  const uint32_t ax=first,ay=read_word(),eta=read_word();
  const MtlxVerifiedBitVec3 v={read_word(),read_word(),read_word()},h={read_word(),read_word(),read_word()};
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);
  const MtlxVerifiedAnisotropicLocalProposal r=mtlx_vf_anisotropic_local_proposal(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalProposal p=mtlx_vf_anisotropic_local_tir_proposal(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalProposal q=mtlx_vf_anisotropic_local_typed_proposal(ax,ay,eta,v,h);
  eq(r.valid);eq(q.valid ? (q.transmission_absent ? 2u : 1u) : 0u);eq(p.valid);
  const uint32_t words[3]={0,UINT32_C(0x80000000),UINT32_C(0xffffffff)};
  if(r.valid){
   preserved++;assert(q.valid && !q.transmission_absent);
   for(unsigned i=0;i<13;++i)assert(r.scalars[i]==q.scalars[i]);
   for(unsigned i=0;i<3;++i){
    MtlxVerifiedScatter a=mtlx_vf_anisotropic_local_sample(r,words[i]),b=mtlx_vf_anisotropic_local_sample(q,words[i]);
    assert(a.valid && b.valid && a.weight==b.weight && a.kind==b.kind);same_vec(a.direction,b.direction);
   }
  }
  if(p.valid){
   accepted++;assert(p.transmission_absent==1 && !p.transmission.valid && p.reflection.kind==0);
   assert(p.power.kernel.threshold==UINT32_C(16777216));
   eq(p.tir_discriminant.lower);eq(p.tir_discriminant.upper);vec(p.reflection.direction);
   for(unsigned i=0;i<13;++i)eq(p.scalars[i]);
   eq(p.power.kernel.threshold);eq(p.power.kernel.reflection_weight);eq(p.power.kernel.transmission_weight);
   assert((p.power.power.raw_transmission&UINT32_C(0x7fffffff))==0);
   if(!r.valid){recovered++;assert(q.valid && q.transmission_absent==1);}
   for(unsigned i=0;i<3;++i){
    MtlxVerifiedScatter s=mtlx_vf_anisotropic_local_sample(p,words[i]);assert(s.valid && s.kind==0);vec(s.direction);eq(s.weight);
    assert(s.weight<=UINT32_C(0x3f800000));same_vec(s.direction,p.reflection.direction);
   }
   MtlxVerifiedAnisotropicLocalProposal bad=p;bad.power.kernel.threshold--;assert(!mtlx_vf_anisotropic_local_sample(bad,0).valid);
   assert(fesetround(FE_DOWNWARD)==0);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);
   assert(!mtlx_vf_anisotropic_local_tir_proposal(ax,ay,eta,v,h).valid);assert(fesetround(FE_TONEAREST)==0);
#if defined(__SSE__)
   unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);_mm_setcsr(csr);
#endif
  }else{assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);}
  assert((fetestexcept(FE_DIVBYZERO|FE_INEXACT)&(FE_DIVBYZERO|FE_INEXACT))==(FE_DIVBYZERO|FE_INEXACT));rows++;
 }
 assert(accepted>5 && recovered>5 && preserved>10);printf("TIR: %u rows, %u certified, %u recovered, %u regular preserved\n",rows,accepted,recovered,preserved);
 return 0;
}
