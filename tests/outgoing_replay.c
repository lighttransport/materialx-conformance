#include "verified_direction.h"
#include "verified_outgoing_program.h"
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
static int same(MtlxVerifiedBitVec3 v,uint32_t x,uint32_t y,uint32_t z) {return v.x==x && v.y==y && v.z==z;}
int main(void) {
 char tag;unsigned rows=0,accepted=0,scatters=0,scatter_accepted=0,delta=0,reflections=0,transmissions=0;
 while(scanf(" %c",&tag)==1) {
  if(tag=='O') {
   uint32_t f[21];for(unsigned j=0;j<21;++j)if(scanf("%"SCNu32,&f[j])!=1)return 2;
   MtlxVerifiedBitVec3 n={f[2],f[3],f[4]},v={f[5],f[6],f[7]},h={f[8],f[9],f[10]};
   if(f[11]) {
    v3 hv=to_vec(h),vv=to_vec(v),out;
    if(f[12]==0)out=v3_sub(v3_scale(hv,2.0f*v3_dot(hv,vv)),vv);
    else if(f[12]==2)out=v3_normalize(v3_neg(vv));
    else {
     float eta=as_float(f[0]),c=clampf(v3_dot(hv,vv),0.0f,1.0f);
     float sint2=eta*eta*(1.0f-c*c),cost=sqrtf(maxf(0.0f,1.0f-sint2));
     out=v3_normalize(v3_sub(v3_scale(hv,eta*c-cost),v3_scale(vv,eta)));
    }
    if(as_bits(out.x)!=f[13] || as_bits(out.y)!=f[14] || as_bits(out.z)!=f[15]) {fprintf(stderr,"vecmath outgoing %u\n",rows);return 1;}
   }
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedOutgoing out=mtlx_vf_checked_outgoing(n,v,h,f[0],f[1]);
   if(out.valid!=f[11] || out.kind!=f[12] || !same(out.direction,f[13],f[14],f[15]) || flags!=fetestexcept(FE_ALL_EXCEPT)) {fprintf(stderr,"outgoing %u\n",rows);return 1;}
   const uint32_t env[8]={h.x,h.y,h.z,v.x,v.y,v.z,f[0],f[16]};
   MtlxVerifiedFloatBounds box[8];for(unsigned j=0;j<8;++j)box[j]=(MtlxVerifiedFloatBounds){env[j],env[j],1};
   MtlxVerifiedFloatBounds d=mtlx_verified_outgoing_discriminant_range(box);
   if(d.valid!=f[17] || (d.valid && (d.lower!=f[18] || d.upper!=f[19])) || mtlx_verified_outgoing_sin_squared(env)!=f[20])return 1;
   accepted+=out.valid;delta+=out.valid && out.kind==2;reflections+=out.valid && out.kind==0;transmissions+=out.valid && out.kind==1;++rows;
  } else if(tag=='S') {
   uint32_t f[17];for(unsigned j=0;j<17;++j)if(scanf("%"SCNu32,&f[j])!=1)return 2;
   MtlxVerifiedBitVec3 n={f[3],f[4],f[5]};
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedScatter out=mtlx_vf_ndf24_world_scatter(f[0],f[1],f[2],n,f[6],f[7],f[8]);
   if(out.valid!=f[9] || out.kind!=f[10] || !same(out.direction,f[11],f[12],f[13]) || out.weight!=f[14] || flags!=fetestexcept(FE_ALL_EXCEPT)) {fprintf(stderr,"scatter %u\n",scatters);return 1;}
   scatter_accepted+=out.valid;++scatters;
  } else return 2;
 }
 if(!feof(stdin) || rows!=226 || scatters!=292 || accepted<50 || scatter_accepted<150 || delta<5 || reflections<10 || transmissions<10)return 2;
 const MtlxVerifiedBitVec3 normal={0,0,0x3f800000u};
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 for(unsigned i=0;i<3;++i) {
  if(fesetround(modes[i]))return 2;
  if(mtlx_vf_checked_outgoing(normal,normal,normal,0x3f000000u,1).valid ||
     mtlx_vf_ndf24_world_scatter(0x3f800000u,0x3f000000u,0x3f000000u,normal,0,0,0).valid || fegetround()!=modes[i])return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
 if(mtlx_vf_checked_outgoing(normal,normal,normal,0x3f000000u,2).valid)return 1;
#if defined(__SSE__)
 const unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);const unsigned unsupported=_mm_getcsr();
 if(mtlx_vf_checked_outgoing(normal,normal,normal,0x3f000000u,1).valid || _mm_getcsr()!=unsupported)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u outgoing rows, %u accepted (%u reflection/%u regular/%u delta); %u scatters, %u accepted; vecmath, FP/non-RNE/FTZ\n",rows,accepted,reflections,transmissions,delta,scatters,scatter_accepted);return 0;
}
