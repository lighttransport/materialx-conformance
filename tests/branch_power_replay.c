#include "verified_direction.h"
#include "verified_float.h"
#include "verified_branch_power_program.h"
#include "verified_ndf_power_program.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
int main(void) {
 char tag;unsigned count=0,accepted=0;uint32_t f,a,e,az,rad,c,r,t,b,af,ar,at;unsigned valid;
 while(scanf(" %c %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %"SCNu32" %u %"SCNu32" %"SCNu32" %"SCNu32,&tag,&f,&a,&e,&az,&rad,&c,&r,&t,&b,&valid,&af,&ar,&at)==14) {
  if(tag!='R')return 2;
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
  const uint32_t env[4]={0,a,e,c};
  MtlxVerifiedSharedAllocation out=mtlx_vf_ndf24_branch_power(f,a,e,az,rad);
  if(out.valid!=valid || (valid && (out.factor!=af || out.reflection!=ar || out.transmission!=at)) ||
     mtlx_verified_reflection_cos_power(env)!=r || mtlx_verified_transmission_cos_power(env)!=t ||
     mtlx_vf_add(r,t).bits!=mtlx_verified_sampled_cos_power(env) ||
     mtlx_vf_scale_unit_power(f,mtlx_verified_sampled_cos_power(env))!=b || flags!=fetestexcept(FE_ALL_EXCEPT))return 1;
  accepted+=valid;++count;
 }
 if(!feof(stdin) || count!=652 || accepted<100)return 2;
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 for(unsigned i=0;i<3;++i) {
  if(fesetround(modes[i]))return 2;
  if(mtlx_vf_ndf24_branch_power(0x3f800000u,0x3f800000u,0x3f000000u,0,0).valid || fegetround()!=modes[i])return 1;
 }
 printf("PASS: %u physical branch rows, %u accepted shared allocations; expression identity, FP state and non-RNE rejection\n",count,accepted);return 0;
}
