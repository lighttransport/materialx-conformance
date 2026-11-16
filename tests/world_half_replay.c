#include "verified_direction.h"
#include "verified_world_program.h"
#include "vecmath.h"
#include <stdio.h>
#include <inttypes.h>
#include <string.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
static float as_float(uint32_t bits) {float f;memcpy(&f,&bits,4);return f;}
static uint32_t as_bits(float f) {uint32_t bits;memcpy(&bits,&f,4);return bits;}
static int same(MtlxVerifiedBitVec3 v,uint32_t x,uint32_t y,uint32_t z) {return v.x==x && v.y==y && v.z==z;}
int main(void) {
 char tag;unsigned count=0,accepted=0,events=0,event_accepted=0;
 while(scanf(" %c",&tag)==1) {
  if(tag=='V') {
   uint32_t v[16];for(unsigned j=0;j<16;++j)if(scanf("%"SCNu32,&v[j])!=1)return 2;
   const MtlxVerifiedBitVec3 normal={v[3],v[4],v[5]};
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);const int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedBranchKernel kernel=mtlx_vf_ndf24_world_branch_kernel(v[0],v[1],v[2],normal,v[6],v[7]);
   MtlxVerifiedBranchEvent event=mtlx_vf_ndf24_world_branch_event(v[0],v[1],v[2],normal,v[6],v[7],v[8]);
   if(kernel.valid!=v[9] || event.valid!=v[9] || event.weight!=v[13] ||
      (v[9] && (kernel.threshold!=v[10] || kernel.reflection_weight!=v[11] || kernel.transmission_weight!=v[12] || event.reflected!=v[14])) ||
      flags!=fetestexcept(FE_ALL_EXCEPT)) {fprintf(stderr,"world event %u\n",events);return 1;}
   ++events;event_accepted+=v[9];continue;
  }
  uint32_t f[23];if(tag!='W')return 2;
  for(unsigned j=0;j<23;++j)if(scanf("%"SCNu32,&f[j])!=1)return 2;
  MtlxVerifiedBitVec3 n={f[1],f[2],f[3]};
  const uint32_t env[4]={n.x,n.y,n.z,(n.z&0x80000000u) ? 0xbf800000u : 0x3f800000u};
  MtlxVerifiedBitVec3 t=mtlx_verified_duff_t(env),b=mtlx_verified_duff_b(env);
  const uint32_t worldEnv[12]={f[12],f[13],f[14],t.x,t.y,t.z,b.x,b.y,b.z,n.x,n.y,n.z};
  MtlxVerifiedBitVec3 raw=mtlx_verified_world_vector(worldEnv);
  if(!same(t,f[6],f[7],f[8]) || !same(b,f[9],f[10],f[11]) || !same(raw,f[15],f[16],f[17])) {fprintf(stderr,"frame row %u\n",count);return 1;}
  if(f[18]) {
   v3 nt=v3_make(as_float(n.x),as_float(n.y),as_float(n.z)),tt,bb;
   onb(nt,&tt,&bb);
   v3 world=to_world(v3_make(as_float(f[12]),as_float(f[13]),as_float(f[14])),tt,bb,nt);
   v3 half=v3_normalize(world);
   if(as_bits(tt.x)!=t.x || as_bits(tt.y)!=t.y || as_bits(tt.z)!=t.z ||
      as_bits(bb.x)!=b.x || as_bits(bb.y)!=b.y || as_bits(bb.z)!=b.z ||
      as_bits(world.x)!=raw.x || as_bits(world.y)!=raw.y || as_bits(world.z)!=raw.z ||
      as_bits(half.x)!=f[19] || as_bits(half.y)!=f[20] || as_bits(half.z)!=f[21]) {fprintf(stderr,"vecmath row %u\n",count);return 1;}
  }
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
  MtlxVerifiedNdfDirection out=mtlx_vf_ndf24_world_half(f[0],n,f[4],f[5]);
  if(out.valid!=f[18] || out.x!=f[19] || out.y!=f[20] || out.z!=f[21] || out.cosine!=f[22] || flags!=fetestexcept(FE_ALL_EXCEPT)) {fprintf(stderr,"world row %u\n",count);return 1;}
  accepted+=out.valid;++count;
 }
 if(!feof(stdin) || count!=391 || events!=391 || accepted<300 || event_accepted<300)return 2;
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 const MtlxVerifiedBitVec3 normal={0,0,0x3f800000u};
 for(unsigned i=0;i<3;++i) {
  if(fesetround(modes[i]))return 2;
  if(mtlx_vf_ndf24_world_half(0x3f000000u,normal,0,0).valid || fegetround()!=modes[i])return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
 const unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);const unsigned unsupported=_mm_getcsr();
 if(mtlx_vf_ndf24_world_half(0x3f000000u,normal,0,0).valid || _mm_getcsr()!=unsupported)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u world-frame rows, %u accepted; %u events, %u accepted; exact Lean/vecmath replay, FP/non-RNE/FTZ checks\n",count,accepted,events,event_accepted);return 0;
}
