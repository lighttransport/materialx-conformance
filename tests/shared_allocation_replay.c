#include "verified_normal.h"
#include <stdio.h>
#include <inttypes.h>
#include <fenv.h>
int main(void) {
 char tag;uint32_t p,r,t,f,ro,to;unsigned valid,count=0,accepted=0;
 while(scanf(" %c %"SCNu32" %"SCNu32" %"SCNu32" %u %"SCNu32" %"SCNu32" %"SCNu32,&tag,&p,&r,&t,&valid,&f,&ro,&to)==8) {
  if(tag!='A')return 2;
  feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
  MtlxVerifiedSharedAllocation a=mtlx_vf_allocate_shared_power(p,r,t);
  if(a.valid!=valid || (valid && (a.factor!=f || a.reflection!=ro || a.transmission!=to)) || flags!=fetestexcept(FE_ALL_EXCEPT))return 1;
  accepted+=valid;++count;
 }
 if(!feof(stdin) || count!=634 || accepted<50)return 2;
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 for(unsigned i=0;i<3;++i) {
  if(fesetround(modes[i]))return 2;
  if(mtlx_vf_allocate_shared_power(0x3f800000u,0x3f000000u,0x3f000000u).valid || fegetround()!=modes[i])return 1;
 }
 printf("PASS: %u shared allocations, %u accepted; exact replay and FP guards\n",count,accepted);return 0;
}
