#include "verified_direction.h"
#include "verified_outgoing_program.h"
#include <assert.h>
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static uint32_t read_word(void){unsigned x;assert(scanf("%u",&x)==1);return (uint32_t)x;}
static void eq(uint32_t x){assert(x==read_word());}
static void same_vec(MtlxVerifiedBitVec3 a,MtlxVerifiedBitVec3 b){assert(a.x==b.x && a.y==b.y && a.z==b.z);}
int main(void){
 unsigned first,rows=0,nulls=0,recovered=0,preserved=0,invalid=0;
 while(scanf("%u",&first)==1){
  const uint32_t ax=first,ay=read_word(),eta=read_word();
  const MtlxVerifiedBitVec3 v={read_word(),read_word(),read_word()},h={read_word(),read_word(),read_word()};
  const MtlxVerifiedBitVec3 normal={0,0,UINT32_C(0x3f800000)};
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);
  const MtlxVerifiedAnisotropicLocalProposal prior=mtlx_vf_anisotropic_local_routed_proposal(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalNull n=mtlx_vf_anisotropic_local_null(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalPrepared p=mtlx_vf_anisotropic_local_prepare(ax,ay,eta,v,h);
  eq(prior.valid);eq(!p.valid ? 0u : p.terminated ? 2u : 1u);eq(n.valid);
  if(n.valid){
   nulls++;eq(n.reflection_norm.lower);eq(n.reflection_norm.upper);eq(n.reflection_z.lower);eq(n.reflection_z.upper);eq(n.discriminant.lower);eq(n.discriminant.upper);
   const uint32_t env[8]={h.x,h.y,h.z,v.x,v.y,v.z,0,0};
   const MtlxVerifiedBitVec3 raw=mtlx_verified_reflected_vector(env);eq(raw.x);eq(raw.y);eq(raw.z);
   const uint32_t dot=mtlx_vf_add(mtlx_vf_add(mtlx_vf_mul(h.x,v.x).bits,mtlx_vf_mul(h.y,v.y).bits).bits,mtlx_vf_mul(h.z,v.z).bits).bits;
   eq(mtlx_vf_clamp_unit(dot));
   assert(!prior.valid && p.valid && p.terminated && p.null_certificate.valid && !p.proposal.valid);recovered++;
  }
  const uint32_t words[3]={0,UINT32_C(0x80000000),UINT32_C(0xffffffff)};
  if(p.valid){
   if(prior.valid){preserved++;assert(!p.terminated);}
   for(unsigned i=0;i<3;++i){
    MtlxVerifiedAnisotropicLocalEvent e=mtlx_vf_anisotropic_local_event(p,words[i]);assert(e.valid);eq(e.terminated);
    if(e.terminated){assert(!e.scatter.valid && !e.scatter.weight);for(unsigned j=0;j<4;++j)eq(0);}
    else{
     assert(e.scatter.valid);eq(e.scatter.direction.x);eq(e.scatter.direction.y);eq(e.scatter.direction.z);eq(e.scatter.weight);
     MtlxVerifiedScatter s=mtlx_vf_anisotropic_local_sample(prior,words[i]);assert(s.valid && s.kind==e.scatter.kind && s.weight==e.scatter.weight);same_vec(s.direction,e.scatter.direction);
    }
   }
   MtlxVerifiedAnisotropicLocalPrepared bad=p;bad.terminated=2;assert(!mtlx_vf_anisotropic_local_event(bad,0).valid);
   bad=p;if(p.terminated)bad.proposal.valid=1;else bad.null_certificate.valid=1;assert(!mtlx_vf_anisotropic_local_event(bad,0).valid);
   assert(fesetround(FE_DOWNWARD)==0);assert(!mtlx_vf_anisotropic_local_event(p,0).valid);assert(!mtlx_vf_anisotropic_local_prepare(ax,ay,eta,v,h).valid);assert(fesetround(FE_TONEAREST)==0);
#if defined(__SSE__)
   unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);assert(!mtlx_vf_anisotropic_local_event(p,0).valid);_mm_setcsr(csr);
#endif
  }else{invalid++;MtlxVerifiedAnisotropicLocalEvent e=mtlx_vf_anisotropic_local_event(p,0);assert(!e.valid && !e.terminated && !e.scatter.valid);}
  eq(mtlx_vf_outgoing_inputs_valid(normal,v,h,eta));
  assert((fetestexcept(FE_DIVBYZERO|FE_INEXACT)&(FE_DIVBYZERO|FE_INEXACT))==(FE_DIVBYZERO|FE_INEXACT));rows++;
 }
 assert(nulls>5 && recovered==nulls && preserved>10 && invalid>0);printf("null events: %u rows, %u certified, %u prior preserved, %u unresolved\n",rows,nulls,preserved,invalid);return 0;
}
