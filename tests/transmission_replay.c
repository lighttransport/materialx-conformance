#include "verified_direction.h"
#include "verified_float.h"
#include "verified_transmission_program.h"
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
static int bounds(MtlxVerifiedFloatBounds b,uint32_t lo,uint32_t hi) {return b.valid && b.lower==lo && b.upper==hi;}
static float fresnel(float c,float eta) {
 float s=eta*eta*(1.0f-c*c);if(s>=1.0f)return 1.0f;
 float cost=sqrtf(1.0f-s),rs=(eta*c-cost)/(eta*c+cost),rp=(c-eta*cost)/(c+eta*cost);
 return 0.5f*(rs*rs+rp*rp);
}
static void native_reference(uint32_t out[4],const uint32_t values[11]) {
 const float a=as_float(values[0]),eta=as_float(values[1]),nv=as_float(values[2]),nl=as_float(values[3]);
 const float nh=as_float(values[4]),oh=as_float(values[5]),ih=as_float(values[6]),hraw2=as_float(values[7]);
 const float a2=a*a,h2=clampf(nh*nh,0.0f,1.0f),d=(1.0f-h2)+a2*h2,D=a2/(MTLX_PI*d*d);
 const float root=sqrtf(a2+(1.0f-a2)*nv*nv),g1=2.0f*nv/(nv+root);
 const float lv=sqrtf(a2+(1.0f-a2)*nv*nv),ll=sqrtf(a2+(1.0f-a2)*nl*nl);
 const float G=2.0f*nv*nl/(nv*ll+nl*lv),density=D*g1*oh/nv,jac=-ih/(eta*eta*hraw2);
 const float pdf=as_float(values[9])*density*jac;
 const float bsdf=(G/g1)*as_float(values[10])*(1.0f-fresnel(oh,eta))*density*jac/nl;
 out[0]=as_bits(pdf);out[1]=as_bits(bsdf);out[2]=as_bits(bsdf*nl/pdf);out[3]=as_bits(jac);
}
int main(void) {
 char tag;unsigned ts=0,ps=0,ws=0,geometries=0,evals=0,packets=0,worlds=0;
 while(scanf(" %c",&tag)==1) {
  if(tag=='T') {
   uint32_t f[43];for(unsigned i=0;i<43;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   const MtlxVerifiedBitVec3 n={f[4],f[5],f[6]},v={f[7],f[8],f[9]},w={f[10],f[11],f[12]};
   if(f[13]) {
    v3 raw=v3_add(to_vec(v),v3_scale(to_vec(w),1.0f/as_float(f[1])));float h2=v3_dot(raw,raw);
    v3 half=v3_scale(raw,1.0f/sqrtf(h2));if(v3_dot(half,to_vec(n))<0.0f)half=v3_neg(half);
    if(as_bits(half.x)!=f[14] || as_bits(half.y)!=f[15] || as_bits(half.z)!=f[16] || as_bits(h2)!=f[17])return 1;
    if(f[21]) {uint32_t reference[4];native_reference(reference,&f[32]);for(unsigned j=0;j<4;++j)if(reference[j]!=f[22+j]) {fprintf(stderr,"native scalar %u field %u\n",ts,j);return 1;}}
   }
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedTransmissionGeometry g=mtlx_vf_transmission_geometry(n,v,w,f[0],f[1]);
   MtlxVerifiedTransmissionEval e=mtlx_vf_transmission_eval(n,v,w,f[0],f[1],f[2],f[3]);
   if(g.valid!=f[13] || e.valid!=f[21]) {fprintf(stderr,"transmission validity %u\n",ts);return 1;}
   if(g.valid && (g.half.x!=f[14] || g.half.y!=f[15] || g.half.z!=f[16] || g.raw_norm!=f[17] || g.jacobian!=f[18] || !bounds(g.jacobian_bounds,f[19],f[20])))return 1;
   if(e.valid && (e.scalar.pdf!=f[22] || e.scalar.bsdf!=f[23] || e.scalar.power!=f[24] || e.scalar.jacobian!=f[25] || e.scalar.jacobian!=g.jacobian ||
       !bounds(e.scalar.pdf_bounds,f[26],f[27]) || !bounds(e.scalar.bsdf_bounds,f[28],f[29]) || !bounds(e.scalar.power_bounds,f[30],f[31])))return 1;
   if(flags!=fetestexcept(FE_ALL_EXCEPT))return 1;
   geometries+=g.valid;evals+=e.valid;++ts;
  } else if(tag=='P') {
   uint32_t f[8];for(unsigned i=0;i<8;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedBsdfPowerPacket p=mtlx_vf_bsdf_power_packet(f[0],f[1],f[2],f[3],f[4]);
   if(p.valid!=f[5] || (p.valid && (p.bsdf!=f[6] || p.power!=f[7])) || flags!=fetestexcept(FE_ALL_EXCEPT)) {fprintf(stderr,"packet %u\n",ps);return 1;}
   packets+=p.valid;++ps;
  } else if(tag=='W') {
   uint32_t f[18];for(unsigned i=0;i<18;++i)if(scanf("%"SCNu32,&f[i])!=1)return 2;
   const MtlxVerifiedBitVec3 n={f[3],f[4],f[5]};
   feclearexcept(FE_ALL_EXCEPT);feraiseexcept(FE_DIVBYZERO);int flags=fetestexcept(FE_ALL_EXCEPT);
   MtlxVerifiedWorldTransmissionPacket p=mtlx_vf_ndf24_world_transmission_packet(f[0],f[1],f[2],n,f[6],f[7],f[8],f[9]);
   if(p.valid!=f[13] || (p.valid && (p.pdf!=f[14] || p.cosine!=f[15] || p.pair.bsdf!=f[16] || p.pair.power!=f[17] || p.scatter.weight!=f[12] || p.scatter.kind!=1)) || flags!=fetestexcept(FE_ALL_EXCEPT)) {fprintf(stderr,"world packet %u\n",ws);return 1;}
   worlds+=p.valid;++ws;
  } else return 2;
 }
 if(!feof(stdin) || ts!=84 || ps!=1200 || ws!=184 || geometries<20 || evals<20 || packets<100 || worlds<10)return 2;
 const MtlxVerifiedBitVec3 n={0,0,0x3f800000u},w={0,0,0xbf800000u};
 const int modes[]={FE_UPWARD,FE_DOWNWARD,FE_TOWARDZERO};
 for(unsigned j=0;j<3;++j) {
  if(fesetround(modes[j]))return 2;
  if(mtlx_vf_transmission_eval(n,n,w,0x3f000000u,0x3f000000u,0x3f800000u,0x3f800000u).valid ||
     mtlx_vf_bsdf_power_packet(0x3f800000u,0x3f800000u,0x3f800000u,0x3f000000u,1).valid || fegetround()!=modes[j])return 1;
 }
 if(fesetround(FE_TONEAREST))return 2;
 if(mtlx_vf_transmission_scalars(NULL).valid || mtlx_vf_bsdf_power_packet(0x3f800000u,0x3f800000u,0x3f800000u,0x3f000000u,2).valid)return 1;
#if defined(__SSE__)
 const unsigned saved=_mm_getcsr();_mm_setcsr(saved|0x8040u);const unsigned unsupported=_mm_getcsr();
 if(mtlx_vf_transmission_eval(n,n,w,0x3f000000u,0x3f000000u,0x3f800000u,0x3f800000u).valid || _mm_getcsr()!=unsupported)return 1;
 _mm_setcsr(saved);
#endif
 printf("PASS: %u transmission rows (%u geometry/%u eval), %u packet rows (%u accepted), %u world rows (%u accepted); native reference, FP/non-RNE/FTZ\n",ts,geometries,evals,ps,packets,ws,worlds);return 0;
}
