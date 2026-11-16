#include "verified_direction.h"
#include "verified_outgoing_program.h"
#include "verified_reflection_horizon_program.h"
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
static unsigned kind(MtlxVerifiedAnisotropicLocalProposal p){return !p.valid ? 0 : p.reflection_absent ? 3 : p.transmission_absent ? 2 : 1;}
int main(void){
 unsigned first,rows=0,accepted=0,recovered=0,preserved=0;
 while(scanf("%u",&first)==1){
  const uint32_t ax=first,ay=read_word(),eta=read_word();
  const MtlxVerifiedBitVec3 v={read_word(),read_word(),read_word()},h={read_word(),read_word(),read_word()};
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);
  const MtlxVerifiedAnisotropicLocalProposal prior=mtlx_vf_anisotropic_local_typed_proposal(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalProposal p=mtlx_vf_anisotropic_local_horizon_proposal(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalProposal q=mtlx_vf_anisotropic_local_routed_proposal(ax,ay,eta,v,h);
  eq(kind(prior));eq(kind(q));eq(p.valid);
  const uint32_t words[3]={0,UINT32_C(0x80000000),UINT32_C(0xffffffff)};
  if(prior.valid){
   preserved++;assert(kind(q)==kind(prior));
   for(unsigned i=0;i<13;++i)assert(prior.scalars[i]==q.scalars[i]);
   for(unsigned i=0;i<3;++i){
    MtlxVerifiedScatter a=mtlx_vf_anisotropic_local_sample(prior,words[i]),b=mtlx_vf_anisotropic_local_sample(q,words[i]);
    assert(a.valid && b.valid && a.weight==b.weight && a.kind==b.kind);same_vec(a.direction,b.direction);
   }
  }
  if(p.valid){
   accepted++;assert(p.reflection_absent==1 && !p.reflection.valid && p.transmission.valid && !p.transmission_absent);
   const uint32_t env[8]={h.x,h.y,h.z,v.x,v.y,v.z,0,0};vec(mtlx_verified_reflected_vector(env));
   eq(p.reflection_norm.lower);eq(p.reflection_norm.upper);eq(p.reflection_z.lower);eq(p.reflection_z.upper);
   vec(p.transmission.direction);for(unsigned i=0;i<13;++i)eq(p.scalars[i]);
   eq(p.power.kernel.threshold);eq(p.power.kernel.reflection_weight);eq(p.power.kernel.transmission_weight);
   assert(p.power.kernel.threshold==0 && (p.power.power.raw_reflection&UINT32_C(0x7fffffff))==0);
   if(!prior.valid){recovered++;assert(kind(q)==3);}
   for(unsigned i=0;i<3;++i){MtlxVerifiedScatter s=mtlx_vf_anisotropic_local_sample(p,words[i]);assert(s.valid && s.kind==1);vec(s.direction);eq(s.weight);assert(s.weight<=UINT32_C(0x3f800000));same_vec(s.direction,p.transmission.direction);}
   MtlxVerifiedAnisotropicLocalProposal bad=p;bad.power.kernel.threshold=1;assert(!mtlx_vf_anisotropic_local_sample(bad,0).valid);
   bad=p;bad.transmission_absent=1;assert(!mtlx_vf_anisotropic_local_sample(bad,0).valid);
   assert(fesetround(FE_DOWNWARD)==0);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);assert(!mtlx_vf_anisotropic_local_horizon_proposal(ax,ay,eta,v,h).valid);assert(fesetround(FE_TONEAREST)==0);
#if defined(__SSE__)
   unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);_mm_setcsr(csr);
#endif
  }else {
   assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);
   if(v.x==UINT32_C(0x3f19999a) && h.x==UINT32_C(0x3f64f92e) && h.z>=UINT32_C(0x3ee4f92a) && h.z<=UINT32_C(0x3ee4f92e)){
    const MtlxVerifiedBitVec3 normal={0,0,UINT32_C(0x3f800000)};
    assert(mtlx_vf_checked_outgoing(normal,v,h,eta,0).valid);
    const uint32_t e[8]={h.x,h.y,h.z,v.x,v.y,v.z,0,0};
    MtlxVerifiedFloatBounds boxes[8];for(unsigned i=0;i<8;++i)boxes[i]=mtlx_vf_range_point(e[i]);
    MtlxVerifiedFloatBounds z=mtlx_vf_range_hull(mtlx_verified_reflection_horizon_real_range(boxes),mtlx_vf_range_point(mtlx_verified_reflected_vector(e).z));
    assert(z.valid && z.upper>0 && z.upper<UINT32_C(0x7f800000));
    assert(!q.valid);
   }
  }
  assert((fetestexcept(FE_DIVBYZERO|FE_INEXACT)&(FE_DIVBYZERO|FE_INEXACT))==(FE_DIVBYZERO|FE_INEXACT));rows++;
 }
 assert(accepted>5 && recovered>5 && preserved>10);printf("horizon: %u rows, %u certified, %u recovered, %u prior preserved\n",rows,accepted,recovered,preserved);return 0;
}
