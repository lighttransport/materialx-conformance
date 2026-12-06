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
static void same_vec(MtlxVerifiedBitVec3 a,MtlxVerifiedBitVec3 b){assert(a.x==b.x && a.y==b.y && a.z==b.z);}
int main(void){
 unsigned first,rows=0,matched=0,preserved=0,invalid=0;
 while(scanf("%u",&first)==1){
  const uint32_t ax=first,ay=read_word(),eta=read_word();
  const MtlxVerifiedBitVec3 v={read_word(),read_word(),read_word()},h={read_word(),read_word(),read_word()};
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);
  const MtlxVerifiedAnisotropicLocalPrepared old=mtlx_vf_anisotropic_local_prepare(ax,ay,eta,v,h);
  const MtlxVerifiedAnisotropicLocalPrepared p=mtlx_vf_anisotropic_local_prepare_indexed(ax,ay,eta,v,h);
  eq(!old.valid ? 0u : old.terminated ? 2u : 1u);eq(!p.valid ? 0u : p.index_matched ? 2u : 1u);
  if(p.valid){
   if(p.index_matched){
    matched++;assert(eta==UINT32_C(0x3f800000) && !old.valid && !p.terminated && !p.proposal.valid && !p.null_certificate.valid);
    assert(p.matched.valid && p.matched.kind==2 && p.matched.weight==UINT32_C(0x3f800000));
    assert(p.matched.direction.x==(v.x^UINT32_C(0x80000000)) && p.matched.direction.y==(v.y^UINT32_C(0x80000000)) && p.matched.direction.z==(v.z^UINT32_C(0x80000000)));
    MtlxVerifiedBitVec3 bad_half={UINT32_C(0x7fc00000),UINT32_C(0xff800000),UINT32_C(0x7f800000)};
    MtlxVerifiedAnisotropicLocalPrepared independent=mtlx_vf_anisotropic_local_prepare_indexed(UINT32_C(0x7fc00000),0,eta,v,bad_half);
    assert(independent.valid && independent.index_matched);same_vec(independent.matched.direction,p.matched.direction);
   }else{preserved++;assert(eta!=UINT32_C(0x3f800000) && old.valid && p.terminated==old.terminated);}
   const uint32_t words[3]={0,UINT32_C(0x80000000),UINT32_C(0xffffffff)};
   for(unsigned i=0;i<3;++i){
    MtlxVerifiedAnisotropicLocalEvent e=mtlx_vf_anisotropic_local_event(p,words[i]);assert(e.valid);
    eq(e.terminated);eq(e.atomic);eq(e.mass);eq(e.scatter.kind);eq(e.scatter.direction.x);eq(e.scatter.direction.y);eq(e.scatter.direction.z);eq(e.scatter.weight);
    if(p.index_matched){assert(e.atomic==1 && e.mass==UINT32_C(0x3f800000) && e.scatter.weight==UINT32_C(0x3f800000));same_vec(e.scatter.direction,p.matched.direction);}
    else{MtlxVerifiedAnisotropicLocalEvent prev=mtlx_vf_anisotropic_local_event(old,words[i]);assert(prev.valid && prev.terminated==e.terminated && prev.scatter.weight==e.scatter.weight && prev.scatter.kind==e.scatter.kind && !e.atomic && !e.mass);same_vec(prev.scatter.direction,e.scatter.direction);}
   }
   MtlxVerifiedAnisotropicLocalPrepared bad=p;bad.index_matched=2;assert(!mtlx_vf_anisotropic_local_event(bad,0).valid);
   if(p.index_matched){bad=p;bad.terminated=1;assert(!mtlx_vf_anisotropic_local_event(bad,0).valid);bad=p;bad.matched.weight--;assert(!mtlx_vf_anisotropic_local_event(bad,0).valid);}
   assert(fesetround(FE_DOWNWARD)==0);assert(!mtlx_vf_anisotropic_local_event(p,0).valid);assert(!mtlx_vf_anisotropic_local_prepare_indexed(ax,ay,eta,v,h).valid);assert(fesetround(FE_TONEAREST)==0);
#if defined(__SSE__)
   unsigned csr=_mm_getcsr();_mm_setcsr(csr|0x8040u);assert(!mtlx_vf_anisotropic_local_event(p,0).valid);_mm_setcsr(csr);
#endif
  }else{invalid++;MtlxVerifiedAnisotropicLocalEvent e=mtlx_vf_anisotropic_local_event(p,0);assert(!e.valid && !e.terminated && !e.atomic);}
  assert((fetestexcept(FE_DIVBYZERO|FE_INEXACT)&(FE_DIVBYZERO|FE_INEXACT))==(FE_DIVBYZERO|FE_INEXACT));rows++;
 }
 assert(matched>40 && preserved>5 && invalid>0);printf("matched events: %u rows, %u atoms, %u prior preserved, %u invalid\n",rows,matched,preserved,invalid);return 0;
}
