#include "vecmath.h"
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#ifndef fmaxf
#endif
#include "fn.inc"
/* usage: h alpha mu n seed -> writes n records (u1,u2,hx,hy,hz,c) as float32 to stdout */
int main(int argc,char**argv){
  float alpha=(float)atof(argv[1]), mu=(float)atof(argv[2]); int n=atoi(argv[3]); pcg32 r; pcg32_seed(&r,(uint64_t)atoll(argv[4]),54u);
  float sv=sqrtf(fmaxf(0.f,1.f-mu*mu)); v3 view=v3_make(sv,0.f,mu);
  for(int i=0;i<n;i++){ float u1=pcg32_f(&r),u2=pcg32_f(&r);
    v3 h=sample_conductor_vndf(view,alpha,alpha,u1,u2);
    float c=v3_dot(h,view); float rec[6]={u1,u2,h.x,h.y,h.z,c}; fwrite(rec,4,6,stdout);}
  return 0;}
