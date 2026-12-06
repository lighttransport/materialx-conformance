#include "verified_direction.h"
#include "verified_surface_program.h"
#include "vecmath.h"
#include <stdio.h>
#include <inttypes.h>
#include <string.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static float as_float(uint32_t bits) {float x;memcpy(&x,&bits,4);return x;}
static uint32_t as_bits(float x) {uint32_t bits;memcpy(&bits,&x,4);return bits;}
static v3 to_vec(MtlxVerifiedBitVec3 v) {return v3_make(as_float(v.x),as_float(v.y),as_float(v.z));}
int main(void) {
 char tag;unsigned rows=0,geo=0,samples=0,accepted=0,reflections=0,transmissions=0,atoms=0;
 while(scanf(" %c",&tag)==1) {
  if(tag=='R') {
   uint32_t f[38];for(unsigned j=0;j<38;++j)if(scanf("%"SCNu32,&f[j])!=1)return 2;
   const MtlxVerifiedBitVec3 n={f[2],f[3],f[4]},v={f[5],f[6],f[7]},w={f[8],f[9],f[10]};
   if(f[11]) {
    v3 raw=v3_add(to_vec(v),to_vec(w));float h2=v3_dot(raw,raw);
    v3 h=v3_scale(raw,1.0f/sqrtf(h2));if(v3_dot(h,to_vec(n))<0.0f)h=v3_neg(h);
    float jac=1.0f/(4.0f*v3_dot(to_vec(v),h));
    if(as_bits(h.x)!=f[12] || as_bits(h.y)!=f[13] || as_bits(h.z)!=f[14] || as_bits(h2)!=f[15] || as_bits(jac)!=f[16])return 1;
   }
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedReflectionGeometry g=mtlx_vf_reflection_geometry(n,v,w,f[0]);
   if(g.valid!=f[11] || (g.valid && (g.half.x!=f[12] || g.half.y!=f[13] || g.half.z!=f[14] || g.raw_norm!=f[15] || g.jacobian!=f[16] ||
      g.jacobian_bounds.lower!=f[17] || g.jacobian_bounds.upper!=f[18]))) {fprintf(stderr,"reflection geometry %u\n",rows);return 1;}
   MtlxVerifiedFloatBounds box[11];for(unsigned j=0;j<11;++j)box[j]=mtlx_vf_range_point(f[27+j]);
   MtlxVerifiedFloatBounds pdf=mtlx_verified_reflection_ndf_pdf_range(box),bsdf=mtlx_verified_reflection_bsdf_range(box);
   if(pdf.valid!=f[19] || bsdf.valid!=f[23] || (pdf.valid && (pdf.lower!=f[20] || pdf.upper!=f[21])) ||
      (bsdf.valid && (bsdf.lower!=f[24] || bsdf.upper!=f[25])) ||
      mtlx_verified_reflection_ndf_pdf(&f[27])!=f[22] || mtlx_verified_reflection_bsdf(&f[27])!=f[26] || flags!=fetestexcept(FE_ALL_EXCEPT))return 1;
   geo+=g.valid;++rows;
  } else if(tag=='S') {
   uint32_t f[20];for(unsigned j=0;j<20;++j)if(scanf("%"SCNu32,&f[j])!=1)return 2;
   const MtlxVerifiedBitVec3 n={f[3],f[4],f[5]};
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedWorldSurfacePacket p=mtlx_vf_ndf24_world_surface_packet(f[0],f[1],f[2],n,f[6],f[7],f[8],f[9]);
   if(p.valid!=f[13] || (p.valid && (p.scatter.kind!=f[14] || p.atomic!=f[15] || p.density!=f[16] || p.cosine!=f[17] ||
      p.coefficient!=f[18] || p.power!=f[19] || p.scatter.weight!=f[12])) || flags!=fetestexcept(FE_ALL_EXCEPT)) {fprintf(stderr,"surface row %u\n",samples);return 1;}
   accepted+=p.valid;reflections+=p.valid && p.scatter.kind==0;transmissions+=p.valid && p.scatter.kind==1;atoms+=p.valid && p.atomic;++samples;
  } else return 2;
 }
 if(!feof(stdin) || rows!=60 || samples!=212 || geo<20 || reflections<5 || transmissions<5 || atoms<5)return 2;
 const MtlxVerifiedBitVec3 n={0,0,0x3f800000u};
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 for(unsigned j=0;j<3;++j) {
  if(fesetround(modes[j]))return 2;
  if(mtlx_vf_reflection_geometry(n,n,n,0x3f000000u).valid || mtlx_vf_ndf24_world_surface_packet(0x3f800000u,0x3f000000u,0x3f800000u,n,0,0,0,0).valid || fegetround()!=modes[j])return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
 if(mtlx_vf_ndf24_world_surface_packet(0x3f800000u,0x3f000000u,0x3f800000u,n,0,0,0,2).valid)return 1;
#if defined(__SSE__)
 const unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);const unsigned unsupported=_mm_getcsr();
 if(mtlx_vf_ndf24_world_surface_packet(0x3f800000u,0x3f000000u,0x3f800000u,n,0,0,0,0).valid || _mm_getcsr()!=unsupported)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u reflection rows, %u geometry accepted; %u surface rows, %u accepted (%u reflection/%u transmission/%u atoms); vecmath and FP guards\n",rows,geo,samples,accepted,reflections,transmissions,atoms);return 0;
}
