#include "vecmath.h"
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include "fn.inc"
int main(int argc,char**argv){
  float alpha=(float)atof(argv[1]), mu=(float)atof(argv[2]);
  float sv=sqrtf(fmaxf(0.f,1.f-mu*mu)); v3 view=v3_make(sv,0.f,mu);
  float u[2];
  while(fread(u,4,2,stdin)==2){ v3 h=sample_conductor_vndf(view,alpha,alpha,u[0],u[1]);
    float rec[6]={u[0],u[1],h.x,h.y,h.z,v3_dot(h,view)}; fwrite(rec,4,6,stdout);}
  return 0;}
