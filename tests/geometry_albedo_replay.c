#include "verified_direction.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(int argc,char **argv) {
 if(argc==3 && !strcmp(argv[1],"--certificate")) {
  unsigned d=(unsigned)strtoul(argv[2],0,10);
  MtlxVerifiedNormalAlbedo a=mtlx_vf_ndf24_geometry_albedo(0x3f800000u,0x3f000000u,d);
  MtlxVerifiedFloatBounds f=mtlx_vf_ndf24_geometry_factor(0x3f800000u,0x3f000000u,d,0x34000000u);
  MtlxVerifiedFloatBounds expected=mtlx_vf_normal_factor(a,0x34000000u);
  if(f.valid!=expected.valid || (f.valid && (f.lower!=expected.lower || f.upper!=expected.upper)))return 1;
  printf("G %u %" PRIu64 " %" PRIu64 " %u\n",a.cells,a.bounds.lower,a.bounds.upper,a.certified);return 0;
 }
 char tag;unsigned points=0,cells=0;
 while(scanf(" %c",&tag)==1) {
  uint32_t a,e,az,r,c,raw,p;
  if(tag=='P') {
   if(scanf("%"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32,&a,&e,&az,&r,&c,&raw,&p)!=7)return 2;
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedNdfDirection h=mtlx_vf_ndf24_half(a,az,r);
   if(!h.valid || h.cosine!=c || mtlx_vf_ndf24_geometry_unit_power(a,e,az,r)!=p || flags!=fetestexcept(FE_ALL_EXCEPT))return 1;
   ++points;
  } else if(tag=='C') {
   unsigned d,i,status;uint32_t ab,bb,sl,sh,cl,ch;uint64_t lo,hi;
   if(scanf("%"SCNu32" %"SCNu32" %u %u %"SCNu32" %"SCNu32" %u %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu64" %"SCNu64,&a,&e,&d,&i,&ab,&bb,&status,&sl,&sh,&cl,&ch,&lo,&hi)!=13)return 2;
   MtlxVerifiedNormalCell cell=mtlx_vf_ndf24_geometry_cell(a,e,d,i);
   MtlxVerifiedFixedBounds b=cell.bounds;
   MtlxVerifiedFloatBounds s=mtlx_vf_ndf24_cos_cell(a,d,i);
   if(cell.fallback!=(status!=2) || !b.valid || b.lower!=lo || b.upper!=hi || mtlx_vf_unit_dyadic_bits(i,d)!=ab || mtlx_vf_unit_dyadic_bits(i+1,d)!=bb)return 1;
   if(status && (!s.valid || s.lower!=sl || s.upper!=sh))return 1;
   if(status) {MtlxVerifiedFloatBounds n=mtlx_vf_ndf_direction_cos_box(s);if(!n.valid || n.lower!=cl || n.upper!=ch)return 1;}
   ++cells;
  } else return 2;
 }
 if(points!=384 || cells!=90)return 2;
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 for(unsigned m=0;m<3;++m) {
  if(fesetround(modes[m]))return 2;
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);
  int flags=fetestexcept(FE_ALL_EXCEPT);
  if(mtlx_vf_ndf24_geometry_cell(0x3f800000u,0x3f000000u,16,0).bounds.valid ||
     mtlx_vf_ndf24_geometry_albedo(0x3f800000u,0x3f000000u,0).bounds.valid ||
     mtlx_vf_ndf24_geometry_unit_power(0x3f800000u,0x3f000000u,0,0)!=0x7fc00000u ||
     fegetround()!=modes[m] || fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
 const uint32_t invalid[]={0,0x80000000u,0xbf000000u,0x3f800001u,0x7f800000u,0x7fc00000u};
 for(unsigned j=0;j<sizeof(invalid)/sizeof(invalid[0]);++j)
  if(mtlx_vf_ndf24_geometry_cell(invalid[j],0x3f000000u,0,0).bounds.valid)return 1;
 if(mtlx_vf_ndf24_geometry_cell(0x3f800000u,0,0,0).bounds.valid ||
    mtlx_vf_ndf24_geometry_cell(0x3f800000u,0x3f000000u,24,0).bounds.valid ||
    mtlx_vf_ndf24_geometry_cell(0x3f800000u,0x3f000000u,0,1).bounds.valid)return 1;
#if defined(__SSE__)
 const unsigned previous=_mm_getcsr();
 _mm_setcsr(previous|0x8040u);
 const unsigned unsupported=_mm_getcsr();
 if(mtlx_vf_ndf24_geometry_cell(0x3f800000u,0x3f000000u,0,0).bounds.valid ||
    mtlx_vf_ndf24_geometry_albedo(0x3f800000u,0x3f000000u,0).bounds.valid ||
    mtlx_vf_ndf24_geometry_unit_power(0x3f800000u,0x3f000000u,0,0)!=0x7fc00000u ||
    _mm_getcsr()!=unsupported)return 1;
 _mm_setcsr(previous);
#endif
 puts("PASS: 384 geometry power points and 90 exact geometry cells");return 0;
}
