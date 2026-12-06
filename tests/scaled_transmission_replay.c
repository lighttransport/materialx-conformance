#include "verified_direction.h"
#include "verified_ranges.h"
#include "verified_scaled_transmission_program.h"
#include "vecmath.h"
#include <stdio.h>
#include <inttypes.h>
#include <string.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static float as_float(uint32_t x){float f;memcpy(&f,&x,4);return f;}
static uint32_t as_bits(float x){uint32_t b;memcpy(&b,&x,4);return b;}
static v3 vector(MtlxVerifiedBitVec3 v){return v3_make(as_float(v.x),as_float(v.y),as_float(v.z));}
static int range_equal(MtlxVerifiedFloatBounds p,const uint32_t *f){return p.valid==f[0] && (!p.valid || (p.lower==f[1]&&p.upper==f[2]));}
int main(void){
 char tag;unsigned ranges=0,geometries=0,packets=0,recovered=0;
 while(scanf(" %c",&tag)==1){
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);int flags=fetestexcept(FE_ALL_EXCEPT);
  if(tag=='A'||tag=='M'){
   uint32_t f[10];for(unsigned i=0;i<10;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   MtlxVerifiedFloatBounds a={f[0],f[1],1},b={f[2],f[3],1};
   MtlxVerifiedFloatBounds p=tag=='A'?mtlx_vf_range_exact_add(a,b):mtlx_vf_range_exact_mul(a,b);
   MtlxVerifiedFloatBounds old=tag=='A'?mtlx_vf_range_add(a,b):mtlx_vf_range_mul(a,b);
   if(!range_equal(p,&f[4]) || !range_equal(old,&f[7])){fprintf(stderr,"exact range row %u\n",ranges);return 1;}
   ++ranges;
  }else if(tag=='G'){
   uint32_t f[20];for(unsigned i=0;i<20;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   MtlxVerifiedBitVec3 n={f[2],f[3],f[4]},v={f[5],f[6],f[7]},w={f[8],f[9],f[10]};
   MtlxVerifiedTransmissionGeometry old=mtlx_vf_transmission_geometry(n,v,w,f[0],f[1]);
   MtlxVerifiedTransmissionGeometry p=mtlx_vf_scaled_transmission_geometry(n,v,w,f[0],f[1]);
   if(old.valid!=f[11] || p.valid!=f[12] || (p.valid && (p.half.x!=f[13] || p.half.y!=f[14] || p.half.z!=f[15] ||
      p.raw_norm!=f[16] || p.jacobian!=f[17] || p.jacobian_bounds.lower!=f[18] || p.jacobian_bounds.upper!=f[19])))return 1;
   if(p.valid){
    float eta=as_float(f[1]);v3 raw=v3_add(v3_scale(vector(v),eta),vector(w));
    float q=v3_dot(raw,raw);v3 half=v3_scale(raw,1.0f/sqrtf(q));if(v3_dot(half,vector(n))<0)half=v3_neg(half);
    float source=q/(eta*eta),jac=-v3_dot(vector(w),half)/(eta*eta*source);
    if(as_bits(half.x)!=f[13] || as_bits(half.y)!=f[14] || as_bits(half.z)!=f[15] || as_bits(source)!=f[16] || as_bits(jac)!=f[17])return 1;
    /* The independent hardware replay may set inexact; restore the fixture flags. */
    feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO|FE_INEXACT);
   }
   ++geometries;
  }else if(tag=='P'){
   uint32_t f[30];for(unsigned i=0;i<30;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   const MtlxVerifiedBitVec3 n={0,0,0x3f800000u};
   MtlxVerifiedScatter s=mtlx_vf_ndf24_world_scatter(f[0],f[1],f[2],n,f[3],f[4],f[5]);
   if(s.valid!=f[7] || (s.valid&&(s.kind!=f[8]||s.weight!=f[9]||s.direction.x!=f[10]||s.direction.y!=f[11]||s.direction.z!=f[12])))return 1;
   MtlxVerifiedWorldTransmissionPacket old=mtlx_vf_ndf24_world_transmission_packet(f[0],f[1],f[2],n,f[3],f[4],f[5],f[6]);
   MtlxVerifiedWorldTransmissionPacket p=mtlx_vf_ndf24_world_scaled_transmission_packet(f[0],f[1],f[2],n,f[3],f[4],f[5],f[6]);
   if(old.valid!=f[13] || p.valid!=f[14] || (p.valid&&(p.pdf!=f[15]||p.cosine!=f[16]||p.pair.bsdf!=f[17]||p.pair.power!=f[18])))return 1;
   MtlxVerifiedWorldSurfacePacket q=mtlx_vf_ndf24_stable_surface_packet(f[0],f[1],f[2],n,f[3],f[4],f[5],f[6]);
   if(q.valid!=f[19] || (q.valid&&(q.scatter.direction.x!=f[20]||q.scatter.direction.y!=f[21]||q.scatter.direction.z!=f[22]||
      q.scatter.weight!=f[23]||q.scatter.kind!=f[24]||q.density!=f[25]||q.cosine!=f[26]||q.coefficient!=f[27]||q.power!=f[28]||q.atomic!=f[29])))return 1;
   recovered+=!old.valid&&p.valid&&s.valid&&(s.weight&0x7fffffffu)!=0;
   ++packets;
  }else return 2;
  if(fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
 }
 MtlxVerifiedFloatBounds a={0x3f800000u,0x3f800000u,1},invalid=a;invalid.valid=0;
 if(mtlx_vf_range_exact_add(invalid,a).valid||mtlx_vf_range_exact_mul(a,invalid).valid)return 1;
 const MtlxVerifiedBitVec3 n={0,0,0x3f800000u},w={0x80000000u,0x80000000u,0xbf800000u};
 int modes[]={FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
 for(unsigned i=0;i<3;++i){if(fesetround(modes[i]))return 2;
  if(mtlx_vf_range_exact_add(a,a).valid||mtlx_vf_range_exact_mul(a,a).valid||mtlx_vf_scaled_transmission_geometry(n,n,w,0x3f000000u,0x3f800001u).valid)return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
 unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);
 if(mtlx_vf_range_exact_add(a,a).valid||mtlx_vf_range_exact_mul(a,a).valid||mtlx_vf_scaled_transmission_geometry(n,n,w,0x3f000000u,0x3f800001u).valid)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u exact ranges, %u scaled geometries, %u packets, %u recovered positive-parent transmission cases; strict replay/FP guards\n",ranges,geometries,packets,recovered);
 return ranges&&geometries&&packets&&recovered?0:1;
}
