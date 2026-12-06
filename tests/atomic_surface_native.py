#!/usr/bin/env python3
"""Exact marginal atomic R/T masses, paired power and recovered collapsed samples."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

def value(bits):
    return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args()
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    generic=physical=accepted=recovered=remaining=0
    groups={};mode_results={};acceptance={}
    def pair_check(k,wr,wt,word,mode,eta,mass,coefficient,power):
        reflected=(word>>8)<k
        count=k if reflected else 2**24-k
        probability=Fraction(count,2**24)
        assert 0<probability<=1 and value(mass)==probability
        budget=value(wr if reflected else wt)
        scale=value(eta)**2 if mode and not reflected else Fraction(1)
        converted=value(coefficient)/probability/scale
        assert 0<=converted<=budget and 0<=value(power)<=budget
        return reflected
    for line in rows.decode().splitlines():
        tag,*fields=line.split();f=list(map(int,fields))
        if tag=='G':
            assert len(f)==14
            r,t,eta,w,mode,kv,k,wr,wt,pv,reflected,mass,coefficient,power=f
            generic+=1
            key=(r,t,eta,mode)
            if key in acceptance:assert acceptance[key]==pv
            acceptance[key]=pv
            if kv:
                p=Fraction(k,2**24)
                assert 0<=k<=2**24 and p*value(wr)+(1-p)*value(wt)<=value(r)+value(t)
                key=('G',r,t,eta,mode)
                group=groups.setdefault(key,(k,value(r)+value(t),{}))
                group[2][(w>>8)<k]=value(power) if pv else Fraction(0)
            if pv:
                assert kv and reflected==pair_check(k,wr,wt,w,mode,eta,mass,coefficient,power)
                accepted+=1
        elif tag=='C':
            assert len(f)==32
            factor,alpha,eta,nx,ny,nz,az,rad,w,mode,av,af,r,t,kv,k,wr,wt,oldsv,oldweight,oldpv,pv,dx,dy,dz,weight,kind,mass,cosine,coefficient,power,atomic=f
            physical+=1
            remaining+=bool(not pv and oldsv and value(oldweight)>0)
            if av:
                assert 0<=value(r)+value(t)<=min(value(factor),Fraction(1))
                if kv:
                    p=Fraction(k,2**24)
                    assert p*value(wr)+(1-p)*value(wt)<=value(r)+value(t)
                    key=('C',*f[:8],mode)
                    group=groups.setdefault(key,(k,value(r)+value(t),{}))
                    group[2][(w>>8)<k]=value(power) if pv else Fraction(0)
            if pv:
                scale=value(eta)**2 if mode and kind==1 else Fraction(1)
                converted=value(coefficient)*value(cosine)/value(mass)/scale
                assert 0<=converted<=value(weight) and 0<=value(power)<=value(weight)
                if atomic:
                    assert cosine==0x3f800000
                    if eta==0x3f800000:
                        assert kind==2 and mass==0x3f800000 and value(power)==min(value(factor),Fraction(1))
                        assert [dx,dy,dz]==[x^0x80000000 for x in [nx,ny,nz]]
                    else:
                        assert av and kv
                        reflected=pair_check(k,wr,wt,w,mode,eta,mass,coefficient,power)
                        assert kind==(0 if reflected else 1)
                        assert weight==(wr if reflected else wt)
                        assert [dx,dy,dz]==([nx,ny,nz] if reflected else [x^0x80000000 for x in [nx,ny,nz]])
                    assert abs(sum(value(x)**2 for x in [dx,dy,dz])-1)<=Fraction(1,1048576)
                else:
                    assert oldpv and kind in (0,1)
                if kind!=1:
                    key=tuple(f[:9]);result=tuple(f[22:32])
                    if key in mode_results:assert mode_results[key]==result
                    mode_results[key]=result
                recovered+=bool(not oldpv and oldsv and value(oldweight)>0)
                accepted+=1
        else:raise RuntimeError('unknown oracle tag')
    averages=0
    for k,budget,branches in groups.values():
        p=Fraction(k,2**24)
        assert p*branches.get(True,Fraction(0))+(1-p)*branches.get(False,Fraction(0))<=budget
        averages+=1
    assert generic and physical and recovered
    print(f'PASS: {generic} generic/{physical} physical rows, {accepted} exact pairs; {averages} rational joint budgets; {recovered} recovered/{remaining} remaining positive-parent rejections',flush=True)
    cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='atomic-surface-') as tmp:
        for i,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(tmp)/f'replay-{i}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('atomic_surface_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0
if __name__=='__main__':raise SystemExit(main())
