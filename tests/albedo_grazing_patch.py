#!/usr/bin/env python3
"""Validate a proposed LightRT conservative-overflow patch without editing LightRT."""
import argparse, ctypes, math, shutil, struct, subprocess, tempfile
from pathlib import Path

PROBE = r'''
#include <string.h>
#include "bsdf.c"
#ifdef MATCHED_OVERLAY
float matched_budget_probe(float mask, float weight, float probability) {
 return matched_mixture_factor(mask, weight, probability);
}
#endif
void grazing_probe(float z,int mode,float *out) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 p.base_weight=1; p.base_color=v3_splat(1); p.specular_weight=1;
 p.specular_color=v3_splat(1); p.specular_ior=1.6f; p.specular_roughness=.70710678f;
 p.openpbr_coat_remap=1; p.transmission=1; p.transmission_color=v3_splat(1); p.opacity=1;
 bsdf_set_energy_mode(mode);
 v3 w=v3_make(sqrtf(fmaxf(0,1-z*z)),0,z); float pdf;
 v3 r=bsdf_eval(&p,v3_make(0,0,1),w,w,&pdf);
 out[0]=r.x; out[1]=r.y; out[2]=r.z; out[3]=pdf;
}
float matched_probe(int conservative) {
 MtlxSpecularLobe lobe; memset(&lobe,0,sizeof lobe);
 lobe.model=MTLX_SPECULAR_DIELECTRIC;
 lobe.frame.ior=v3_splat(1.0f);
 lobe.frame.roughness=lobe.frame.roughness_y=0.5f;
 lobe.tint=v3_splat(1.0f);
 bsdf_set_energy_mode(conservative);
 return specular_closure_response_ex(&lobe,0x1p-30f,0x1p-30f,1.0f,0.0f,0.0f,
     0x1p-30f,conservative ? 1.0 : -1.0).x;
}
int matched_sample_probe(int conservative,int rough) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 p.base_weight=1; p.base_color=v3_splat(1); p.specular_weight=1;
 p.specular_color=v3_splat(1); p.specular_ior=1.0f;
 p.transmission=1; p.transmission_color=v3_splat(1); p.opacity=1;
 if (rough) {
    p.openpbr_coat_remap=1;
    p.specular_roughness=0.70710678f;
 }
 bsdf_set_energy_mode(conservative);
 v3 wo=v3_make(1.0f,0.0f,rough ? 0x1p-80f : 0x1p-30f);
 for (unsigned seed=0;seed<64;++seed) {
    pcg32 rng; pcg32_seed(&rng,seed,0);
    BsdfSample out;
    if (!bsdf_sample(&p,v3_make(0,0,1),wo,&rng,&out) || !out.crossed) continue;
    if (out.specular && out.transmission && out.pdf==1.0f &&
        out.wi.x==-wo.x && out.wi.y==-wo.y && out.wi.z==-wo.z &&
        isfinite(out.throughput.x) && out.throughput.x>0.0f) return 1;
 }
 return 0;
}

int dielectric_allocation_overrun_probe(void) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 p.base_weight=1; p.base_color=v3_splat(1);
 p.transmission=0x1p-149f;
 Layers layers=extract(&p);
 return layers.diffuse_base_scale==1.0f && layers.glass_w==0x1p-149f;
}

float lambert_coefficient_probe(float share) {
 return share * MTLX_INV_PI;
}

float matched_subgrid_probe(int conservative,float tint) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 p.base_weight=1; p.base_color=v3_splat(1); p.specular_weight=1;
 p.specular_color=v3_splat(1); p.specular_ior=1.0f;
 p.transmission=0x1p-32f; p.transmission_color=v3_splat(tint); p.opacity=1;
 bsdf_set_energy_mode(conservative);
 Layers layers=extract(&p);
 if (!(layers.pg>0.0f && layers.pg<0x1p-24f)) return -1.0f;
 pcg32 rng={0,1};
 BsdfSample out;
 if (!bsdf_sample(&p,v3_make(0,0,1),v3_make(0,0,1),&rng,&out) || !out.crossed)
    return -1.0f;
 return out.throughput.x;
}

int normalized_diffusion_enabled(void) { return MTLX_SSS_NORMALIZED_DIFFUSION; }

void diffuse_eval_probe(float trans,float nv,int mode,float *out) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 p.base_weight=1; p.base_color=v3_splat(1); p.specular_weight=0;
 p.specular_color=v3_splat(1); p.specular_ior=1.0f;
 p.openpbr_coat_remap=1;
 p.transmission=trans; p.transmission_color=v3_splat(1); p.opacity=1;
 bsdf_set_energy_mode(mode);
 v3 N=v3_make(0,0,1);
 v3 wo=v3_make(sqrtf(fmaxf(0,1-nv*nv)),0,nv);
 float pdf;
 v3 f=bsdf_eval(&p,N,wo,wo,&pdf);
 out[0]=f.x; out[1]=pdf;
}

#ifdef MATCHED_OVERLAY
void matched_diffuse_probe(float trans,float nv,float *out) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 p.base_weight=1; p.base_color=v3_splat(1); p.specular_weight=0;
 p.specular_color=v3_splat(1); p.specular_ior=1.0f;
 p.openpbr_coat_remap=1;
 p.transmission=trans; p.transmission_color=v3_splat(1); p.opacity=1;
 bsdf_set_energy_mode(1);
 Layers L=extract(&p);
 v3 N=v3_make(0,0,1);
 v3 wo=v3_make(sqrtf(fmaxf(0,1-nv*nv)),0,nv);
 float pdf;
 v3 f=eval_reflection(&L,N,wo,wo,&pdf);
 out[0]=L.diffuse_base_scale; out[1]=L.glass_w; out[2]=L.diffuse_coefficient;
 out[3]=f.x; out[4]=L.diff_color.x; out[5]=matched_specular_reserve(&L);
}

float matched_cap_probe(float glass) { return matched_opaque_cap(glass); }
float matched_alloc_probe(float opaque,float glass) { return matched_opaque_allocation(opaque,glass); }
float matched_coef_probe(float allocation) { return matched_lambert_coefficient(allocation); }
void matched_reserve_probe(float spec,float coat,float sheen,float trans,float *out) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 p.base_weight=1; p.base_color=v3_splat(1); p.specular_weight=spec;
 p.specular_color=v3_splat(1); p.specular_ior=1.0f;
 p.coat_weight=coat; p.sheen_weight=sheen;
 p.openpbr_coat_remap=0;
 p.transmission=trans; p.transmission_color=v3_splat(1); p.opacity=1;
 bsdf_set_energy_mode(1);
 Layers L=extract(&p);
 out[0]=L.diffuse_base_scale; out[1]=L.glass_w;
 out[2]=matched_specular_reserve(&L); out[3]=L.diffuse_coefficient;
}
void matched_exclusion_probe(int model,int lobes,float *out) {
 OpenPBRParams p; memset(&p,0,sizeof p);
 MtlxDiffuseLobe lobes_buf[1]; memset(lobes_buf,0,sizeof lobes_buf);
 p.base_weight=1; p.base_color=v3_splat(1); p.specular_weight=0;
 p.specular_color=v3_splat(1); p.specular_ior=1.0f;
 p.openpbr_coat_remap=1;
 p.transmission=0x1p-149f; p.transmission_color=v3_splat(1); p.opacity=1;
 p.diffuse_model=model; p.diffuse_lobe_count=lobes; p.diffuse_lobes[0]=lobes_buf[0];
 bsdf_set_energy_mode(1);
 Layers L=extract(&p);
 out[0]=L.diffuse_base_scale; out[1]=L.diffuse_subsurface_scale;
 out[2]=L.diffuse_coefficient; out[3]=L.diff_color.x;
}
#endif

'''

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--source',type=Path,required=True)
 ap.add_argument('--patch',type=Path,required=True)
 args=ap.parse_args(); source=args.source.resolve()
 with tempfile.TemporaryDirectory(prefix='albedo-grazing-') as tmp:
  tmp=Path(tmp); overlay=tmp/'overlay'; overlay.mkdir()
  shutil.copy2(source/'bsdf.c',overlay/'bsdf.c')
  subprocess.run(['patch','--batch','--directory',str(overlay),'-p3','-i',str(args.patch.resolve())],check=True,capture_output=True)
  probe=tmp/'probe.c'; probe.write_text(PROBE)
  functions=[]
  matched_functions=[]
  sample_functions=[]
  subgrid_functions=[]
  diffuse_eval_functions=[]
  for name,include in [('original',source),('patched',overlay)]:
   lib=tmp/(name+'.so')
   defines=['-DMATCHED_OVERLAY'] if name=='patched' else []
   subprocess.run(['cc','-shared','-fPIC','-O2','-fno-fast-math','-ffp-contract=off',
    *defines,'-I',str(include),'-I',str(source),str(probe),'-lm','-lpthread','-o',str(lib)],check=True)
   loaded=ctypes.CDLL(str(lib))
   if name=='patched':
    budget=loaded.matched_budget_probe
    budget.argtypes=[ctypes.c_float]*3
    budget.restype=ctypes.c_float
    cap=loaded.matched_cap_probe
    cap.argtypes=[ctypes.c_float]
    cap.restype=ctypes.c_float
    alloc=loaded.matched_alloc_probe
    alloc.argtypes=[ctypes.c_float]*2
    alloc.restype=ctypes.c_float
    coef=loaded.matched_coef_probe
    coef.argtypes=[ctypes.c_float]
    coef.restype=ctypes.c_float
    diffuse=loaded.matched_diffuse_probe
    diffuse.argtypes=[ctypes.c_float,ctypes.c_float,ctypes.POINTER(ctypes.c_float)]
    diffuse.restype=None
    exclusion=loaded.matched_exclusion_probe
    exclusion.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_float)]
    exclusion.restype=None
    reserve=loaded.matched_reserve_probe
    reserve.argtypes=[ctypes.c_float,ctypes.c_float,ctypes.c_float,ctypes.c_float,
                      ctypes.POINTER(ctypes.c_float)]
    reserve.restype=None
   if name=='original':
    overrun=loaded.dielectric_allocation_overrun_probe
    overrun.argtypes=[]
    overrun.restype=ctypes.c_int
    assert overrun()==1,'native allocation no longer reproduces the subnormal overrun'
    lambert=loaded.lambert_coefficient_probe
    lambert.argtypes=[ctypes.c_float]
    lambert.restype=ctypes.c_float
   fn=loaded.grazing_probe
   matched=loaded.matched_probe
   matched.argtypes=[ctypes.c_int]
   matched.restype=ctypes.c_float
   matched_functions.append(matched)
   sample=loaded.matched_sample_probe
   sample.argtypes=[ctypes.c_int,ctypes.c_int]
   sample.restype=ctypes.c_int
   sample_functions.append(sample)
   subgrid=loaded.matched_subgrid_probe
   subgrid.argtypes=[ctypes.c_int,ctypes.c_float]
   subgrid.restype=ctypes.c_float
   subgrid_functions.append(subgrid)
   fn.argtypes=[ctypes.c_float,ctypes.c_int,ctypes.POINTER(ctypes.c_float)]
   functions.append(fn)
   deval=loaded.diffuse_eval_probe
   deval.argtypes=[ctypes.c_float,ctypes.c_float,ctypes.c_int,ctypes.POINTER(ctypes.c_float)]
   deval.restype=None
   diffuse_eval_functions.append(deval)
  failures=0; cases=0
  for exponent in range(-149,1):
   z=2.**exponent
   for mode in (0,1):
    rows=[]
    for fn in functions:
     out=(ctypes.c_float*4)(); fn(z,mode,out); rows.append(list(out))
    before,after=rows
    if mode==0:
     assert struct.pack('4f',*before)==struct.pack('4f',*after),(exponent,mode,before,after)
    else:
     assert all(math.isfinite(x) for x in after),(exponent,after)
     if all(math.isfinite(x) for x in before):
      assert struct.pack('4f',*before)==struct.pack('4f',*after),(exponent,before,after)
     else: failures+=1
    cases+=1
  assert failures>0,'reproducer no longer exercises overflow'
  original, patched=matched_functions
  assert struct.pack('f',original(0))==struct.pack('f',patched(0))
  assert 0 < original(1) < math.inf and patched(1)==0
  print('matched grazing: conservative reflection becomes zero; reference bit-identical')
  original_sample, patched_sample=sample_functions
  assert original_sample(0,0)==patched_sample(0,0)==0
  assert original_sample(1,0)==0 and patched_sample(1,0)==1
  assert original_sample(1,1)==0 and patched_sample(1,1)==1
  print('matched grazing: conservative sampler returns the antipodal transmission atom')
  original_subgrid, patched_subgrid=subgrid_functions
  before,after=original_subgrid(1,1),patched_subgrid(1,1)
  assert 0 < after < before/16, (before,after)
  assert after == (1 - 2.**-22) * 2.**-8, after
  assert patched_subgrid(1,2)==after
  assert patched_subgrid(1,-1)==0
  assert struct.pack('f',original_subgrid(0,2))==struct.pack('f',patched_subgrid(0,2))
  print('matched subgrid: conservative throughput uses one grid step as divisor')
  ulp=2.**-149
  coefficient=lambert(2*ulp)
  assert coefficient==ulp and math.pi*coefficient>2*ulp
  print('native Lambert rounding: one subnormal BRDF step integrates to more than two share steps')
  assert ctypes.c_float(2*ulp/.75).value==3*ulp
  assert budget(1,2*ulp,.75)==2*ulp
  for weight in (0,ulp,2*ulp,3*ulp,2.**-126,2.**-32,.5,1):
   for probability in (2.**-24,3*2.**-24,.25,.5,.75,1):
    for mask in (0,.5,1):
     factor=budget(mask,weight,probability)
     assert 0<=factor and factor*probability<=weight,(mask,weight,probability,factor)
  print('native dielectric allocation: diffuse rounds to one with positive glass weight')
  print('matched glass budget: predecessor corrects subnormal division across the cap')
  invpi=struct.unpack('f',struct.pack('f',1.0/math.pi))[0]
  ndiff=loaded.normalized_diffusion_enabled
  ndiff.argtypes=[]
  ndiff.restype=ctypes.c_int
  print('matched diffuse: normalized diffusion disabled, so the Lambert shape is exactly one')
  assert ndiff()==0, 'normalized-diffusion shape exclusion must be rechecked'
  lambert=(ctypes.c_float*4)(); eon=(ctypes.c_float*4)(); lobes=(ctypes.c_float*4)()
  exclusion(0,0,lambert); exclusion(1,0,eon); exclusion(0,1,lobes)
  assert lambert[0]>0.0 and lambert[2]>0.0,(list(lambert),)
  assert all(x==0.0 for x in eon),(list(eon),)
  assert all(x==0.0 for x in lobes),(list(lobes),)
  print('matched diffuse: non-Lambert and explicit-lobe models excluded from the certified domain')
  base=(ctypes.c_float*4)(); spec=(ctypes.c_float*4)(); coat=(ctypes.c_float*4)()
  sheen=(ctypes.c_float*4)(); allr=(ctypes.c_float*4)()
  reserve(0.0,0.0,0.0,2.**-149,base)
  reserve(0.5,0.0,0.0,2.**-149,spec)
  reserve(0.0,0.5,0.0,2.**-149,coat)
  reserve(0.0,0.0,0.5,2.**-149,sheen)
  reserve(1.0,1.0,1.0,2.**-149,allr)
  for row in (base,spec,coat,sheen,allr):
   assert 0.0<=row[2]<=1.0,(list(row),)
   assert row[0]+row[2]<=1.0+1e-12,(list(row),)
  assert spec[0]<base[0] and coat[0]<base[0] and sheen[0]<base[0]
  assert allr[0]==0.0,(list(allr),)
  print('matched diffuse: specular/libm reserve caps the opaque allocation')
  assert struct.pack('f',cap(0.0))==struct.pack('f',1.0)
  assert struct.pack('f',cap(ulp))==struct.pack('f',1.0-2.**-24)
  assert struct.pack('f',alloc(1.0,ulp))==struct.pack('f',1.0-2.**-24)
  assert struct.pack('f',coef(1.0))==struct.pack('f',invpi)
  assert coef(alloc(1.0,ulp))<=alloc(1.0,ulp)*invpi
  for trans in (0.0,ulp,2*ulp,2.**-126,2.**-32,.25,.5,.75,1.0):
   for nv in (1.0,.8,.5,.1,.01,2.**-30):
    out=(ctypes.c_float*6)(); diffuse(trans,nv,out)
    a,g,cf,f,col,reserve=out
    assert 0.0<=reserve<=1.0,(trans,nv,reserve)
    assert a+reserve<=1.0+1e-12,(trans,nv,a,reserve)
    assert 0.0<=f and math.isfinite(f),(trans,nv,f)
    assert a+g<=1.0+1e-12,(trans,nv,a,g)
    assert math.pi*f<=a+1e-9,(trans,nv,f,a)
    assert cf<=a*invpi+1e-12,(trans,nv,cf,a)
  original_eval,patched_eval=diffuse_eval_functions
  for trans in (0.0,ulp,2*ulp,2.**-126,2.**-32,.25,.5,.75,1.0):
   for nv in (1.0,.8,.5,.1,.01,2.**-30):
    before=(ctypes.c_float*2)(); after=(ctypes.c_float*2)()
    original_eval(trans,nv,0,before); patched_eval(trans,nv,0,after)
    assert struct.pack('2f',*before)==struct.pack('2f',*after),(trans,nv,list(before),list(after))
    original_eval(trans,nv,1,before); patched_eval(trans,nv,1,after)
    assert after[0]<=before[0]*(1+1e-6)+1e-12,(trans,nv,before[0],after[0])
  print('matched diffuse: opaque allocation plus glass stays in budget; Lambert energy fits the share')
  print('matched diffuse: guarded coefficient rounds down; reference bit-identical')
  print(f'grazing patch: {cases} cases pass; {failures} conservative overflows fixed; reference bit-identical')

if __name__=='__main__': main()
