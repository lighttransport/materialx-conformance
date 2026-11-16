#include "verified_direction.h"
#include "verified_normal.h"
#include "verified_float.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void) {
 uint32_t a,w,expected,c,r;unsigned rows=0,accepted=0;
 while(scanf("%"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32,&a,&w,&expected,&c,&r)==5) {
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
  if(mtlx_vf_ndf_alpha_collapsed(a)!=expected)return 1;
  if(expected) {
   const uint32_t u=mtlx_vf_pcg_uniform_bits(w);
   const uint32_t numerator=mtlx_vf_sub(0x3f800000u,u).bits;
   const uint32_t square=mtlx_vf_mul(a,a).bits;
   const uint32_t slope=mtlx_vf_sub(square,0x3f800000u).bits;
   const uint32_t denominator=mtlx_vf_add(0x3f800000u,mtlx_vf_mul(slope,u).bits).bits;
   const uint32_t cosine=mtlx_vf_sqrt(mtlx_vf_div(numerator,denominator).bits).bits;
   if((a&0x7fffffffu) && mtlx_vf_ggx_ndf_cos(a,u)!=cosine)return 1;
   uint32_t radius=mtlx_vf_sqrt(mtlx_vf_sub(0x3f800000u,mtlx_vf_mul(cosine,cosine).bits).bits).bits;
   if(cosine!=c || cosine!=0x3f800000u || radius!=r || radius!=0)return 1;
   if(a && a<0x80000000u) {
    MtlxVerifiedNdfDirection h=mtlx_vf_ndf24_half(a,w^0x9e3779b9u,w);
    if(!h.valid || (h.x&0x7fffffffu) || (h.y&0x7fffffffu) || h.z!=0x3f800000u)return 1;
   }
   ++accepted;
  }
  if(fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
  int modes[]={FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
  for(unsigned i=0;i<3;++i){if(fesetround(modes[i]))return 2;if(mtlx_vf_ndf_alpha_collapsed(a))return 1;}
  if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
  unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);
  if(mtlx_vf_ndf_alpha_collapsed(a))return 1;
  _mm_setcsr(saved);
#endif
  ++rows;
 }
 printf("PASS: %u collapse classification rows, %u atomic cosines/radii, local directions and FP gates\n",rows,accepted);
 return rows && accepted ? 0 : 1;
}
