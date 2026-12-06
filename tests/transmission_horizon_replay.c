#include "verified_direction.h"
#include "verified_outgoing_program.h"
#include "verified_transmission_horizon_program.h"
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
static void same_event(MtlxVerifiedAnisotropicLocalEvent a,MtlxVerifiedAnisotropicLocalEvent b){assert(a.valid && b.valid && a.atomic==b.atomic && a.mass==b.mass && a.terminated==b.terminated && a.scatter.kind==b.scatter.kind && a.scatter.weight==b.scatter.weight && a.scatter.direction.x==b.scatter.direction.x && a.scatter.direction.y==b.scatter.direction.y && a.scatter.direction.z==b.scatter.direction.z);}
int main(void){
 unsigned first,rows=0,accepted=0,preserved=0,recovered=0;
 while(scanf("%u",&first)==1){
  const uint32_t ax=first,ay=read_word(),eta=read_word();
  const MtlxVerifiedBitVec3 v={read_word(),read_word(),read_word()},h={read_word(),read_word(),read_word()};
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);
  const MtlxVerifiedAnisotropicLocalPrepared old=mtlx_vf_anisotropic_local_prepare_indexed(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalProposal p=mtlx_vf_anisotropic_local_transmission_horizon(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalPrepared full=mtlx_vf_anisotropic_local_prepare_extended(ax,ay,eta,v,h);
  eq(old.valid);eq(!full.valid ? 0u : old.valid ? 1u : 2u);eq(p.valid);
  const uint32_t words[3]={0,UINT32_C(0x80000000),UINT32_C(0xffffffff)};
  if(old.valid){preserved++;for(unsigned i=0;i<3;++i)same_event(mtlx_vf_anisotropic_local_event(old,words[i]),mtlx_vf_anisotropic_local_event(full,words[i]));}
  if(p.valid){
   accepted++;assert(!old.valid && full.valid && !full.terminated && !full.index_matched);recovered++;
   assert(p.reflection.valid && !p.transmission.valid && p.transmission_absent && !p.reflection_absent);
   vec(p.reflection.direction);vec(p.transmission.direction);
   eq(p.transmission_discriminant.lower);eq(p.transmission_discriminant.upper);
   eq(p.transmission_raw_norm.lower);eq(p.transmission_raw_norm.upper);eq(p.transmission_norm.lower);eq(p.transmission_norm.upper);eq(p.transmission_z.lower);eq(p.transmission_z.upper);
   for(unsigned i=0;i<13;++i){eq(p.scalars[i]);}eq(p.power.kernel.threshold);eq(p.power.kernel.reflection_weight);eq(p.power.kernel.transmission_weight);
   assert(p.power.kernel.threshold==UINT32_C(16777216) && (p.power.power.raw_transmission&UINT32_C(0x7fffffff))==0);
   for(unsigned i=0;i<3;++i){MtlxVerifiedScatter s=mtlx_vf_anisotropic_local_sample(p,words[i]);assert(s.valid && s.kind==0);vec(s.direction);eq(s.weight);assert(s.weight<=UINT32_C(0x3f800000));MtlxVerifiedAnisotropicLocalEvent e=mtlx_vf_anisotropic_local_event(full,words[i]);assert(e.valid && !e.terminated && !e.atomic && !e.mass && e.scatter.weight==s.weight);}
   MtlxVerifiedAnisotropicLocalProposal bad=p;bad.power.kernel.threshold--;assert(!mtlx_vf_anisotropic_local_sample(bad,0).valid);
   assert(fesetround(FE_DOWNWARD)==0);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);assert(!mtlx_vf_anisotropic_local_prepare_extended(ax,ay,eta,v,h).valid);assert(fesetround(FE_TONEAREST)==0);
#if defined(__SSE__)
   unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);_mm_setcsr(csr);
#endif
  }else {
   assert(!mtlx_vf_anisotropic_local_sample(p,0).valid);
   if(!old.valid && h.x==UINT32_C(0x3f7aee32)){
    const MtlxVerifiedBitVec3 normal={0,0,UINT32_C(0x3f800000)};
    assert(mtlx_vf_checked_outgoing(normal,v,h,eta,1).valid);
    const uint32_t c=mtlx_vf_clamp_unit(mtlx_vf_add(mtlx_vf_add(mtlx_vf_mul(h.x,v.x).bits,mtlx_vf_mul(h.y,v.y).bits).bits,mtlx_vf_mul(h.z,v.z).bits).bits);
    const uint32_t e[8]={h.x,h.y,h.z,v.x,v.y,v.z,eta,c};MtlxVerifiedFloatBounds boxes[8];for(unsigned i=0;i<8;++i)boxes[i]=mtlx_vf_range_point(e[i]);
    const MtlxVerifiedFloatBounds z=mtlx_vf_range_hull(mtlx_verified_transmission_horizon_z_range(boxes),mtlx_vf_range_point(mtlx_verified_transmitted_raw(e).z));
    assert(z.valid && (z.lower&UINT32_C(0x80000000)) && (z.lower&UINT32_C(0x7fffffff))!=0 && !full.valid);
   }
  }
  const uint32_t dot=mtlx_vf_add(mtlx_vf_add(mtlx_vf_mul(h.x,v.x).bits,mtlx_vf_mul(h.y,v.y).bits).bits,mtlx_vf_mul(h.z,v.z).bits).bits;eq(mtlx_vf_clamp_unit(dot));
  assert((fetestexcept(FE_DIVBYZERO|FE_INEXACT)&(FE_DIVBYZERO|FE_INEXACT))==(FE_DIVBYZERO|FE_INEXACT));rows++;
 }
 assert(accepted>5 && recovered==accepted && preserved>10);printf("transmission horizon: %u rows, %u recovered, %u preserved\n",rows,recovered,preserved);return 0;
}
