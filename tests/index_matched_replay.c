#include "verified_direction.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
#if defined(__SSE__)
#include <xmmintrin.h>
#endif
int main(void) {
 uint32_t f[18];unsigned rows=0,accepted=0;
 while(scanf("%"SCNu32,&f[0])==1) {
  for(unsigned i=1;i<18;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
  MtlxVerifiedBitVec3 n={f[1],f[2],f[3]},v={f[4],f[5],f[6]};
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
  MtlxVerifiedWorldSurfacePacket p=mtlx_vf_index_matched_packet(f[0],n,v);
  if(p.valid!=f[7] || fetestexcept(FE_ALL_EXCEPT)!=flags)return 1;
  if(p.valid) {
   if(!p.scatter.valid || p.scatter.direction.x!=f[8] || p.scatter.direction.y!=f[9] ||
      p.scatter.direction.z!=f[10] || p.scatter.weight!=f[11] || p.scatter.kind!=f[12] ||
      p.density!=f[13] || p.cosine!=f[14] || p.coefficient!=f[15] || p.power!=f[16] || p.atomic!=f[17])return 1;
   ++accepted;
  }
  if(f[1]==f[4] && f[2]==f[5] && f[3]==f[6]) {
   const uint32_t words[]={0,1,255,256,0x7fffffff,0x80000000,0xffffff00,0xffffffff};
   const uint32_t alphas[]={0,1,0x3f000000,0x3f800000};
   for(unsigned a=0;a<4;++a)for(unsigned w=0;w<8;++w)for(unsigned mode=0;mode<2;++mode) {
    MtlxVerifiedWorldSurfacePacket q=mtlx_vf_ndf24_index_aware_surface_packet(f[0],alphas[a],0x3f800000,n,words[w],words[7-w],words[w],mode);
    if(q.valid!=p.valid || (q.valid && (q.scatter.direction.x!=p.scatter.direction.x || q.scatter.direction.y!=p.scatter.direction.y ||
       q.scatter.direction.z!=p.scatter.direction.z || q.density!=p.density || q.coefficient!=p.coefficient || q.power!=p.power || !q.atomic)))return 1;
   }
   const uint32_t bad[]={0xbf000000,0x3f800001,0x7f800000,0x7fc00001};
   for(unsigned a=0;a<4;++a)if(mtlx_vf_ndf24_index_aware_surface_packet(f[0],bad[a],0x3f800000,n,0,0,0,0).valid)return 1;
   if(mtlx_vf_ndf24_index_aware_surface_packet(f[0],0x3f000000,0x3f800000,n,0,0,0,2).valid)return 1;
  }
  int modes[]={FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
  for(unsigned i=0;i<3;++i){if(fesetround(modes[i]))return 2;if(mtlx_vf_index_matched_packet(f[0],n,v).valid)return 1;}
  if(fesetround(FE_TONEAREST))return 2;
#if defined(__SSE__)
  unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);
  if(mtlx_vf_index_matched_packet(f[0],n,v).valid)return 1;
  _mm_setcsr(saved);
#endif
  ++rows;
 }
 printf("PASS: %u exact index-matched rows, %u accepted; flags/rounding/FTZ gates\n",rows,accepted);
 return rows && accepted ? 0 : 1;
}
