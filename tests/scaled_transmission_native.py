#!/usr/bin/env python3
"""Exact singleton bounds and scaled half/Jacobian reconstruction with independent real geometry."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

def value(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
def finite(bits):return bits&0x7fffffff<0x7f800000

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args()
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    import mpmath as mp
    mp.mp.dps=120
    def exact(x):
        q=value(x);return mp.mpf(q.numerator)/q.denominator
    counts={'ranges':0,'singleton':0,'geometry':0,'packets':0,'recovered':0,'target':0}
    for line in rows.decode().splitlines():
        tag,*fields=line.split();f=list(map(int,fields))
        if tag in ('A','M'):
            assert len(f)==10
            al,au,bl,bu,valid,lo,hi,ov,ol,ou=f
            if valid:
                assert all(map(finite,[al,au,bl,bu,lo,hi]))
                assert value(al)<=value(au) and value(bl)<=value(bu)
                corners=[value(a)+value(b) if tag=='A' else value(a)*value(b) for a in [al,au] for b in [bl,bu]]
                assert value(lo)<=min(corners)<=max(corners)<=value(hi)
                if ov:assert value(ol)<=value(lo)<=value(hi)<=value(ou)
                counts['singleton']+=lo==hi
            counts['ranges']+=1
        elif tag=='G':
            assert len(f)==20
            if f[12]:
                eta=exact(f[1]);n=list(map(exact,f[2:5]));v=list(map(exact,f[5:8]));w=list(map(exact,f[8:11]))
                raw=[a+b/eta for a,b in zip(v,w)];q=sum(x*x for x in raw)
                h=[x/mp.sqrt(q) for x in raw]
                if sum(x*y for x,y in zip(h,n))<0:h=[-x for x in h]
                jac=-sum(x*y for x,y in zip(w,h))/(eta*eta*q)
                assert exact(f[18])<=jac<=exact(f[19]) and exact(f[18])<=exact(f[17])<=exact(f[19])
                assert abs(sum(value(x)**2 for x in f[13:16])-1)<=Fraction(1,32768)
                counts['geometry']+=1
        elif tag=='P':
            assert len(f)==30
            factor,alpha,eta,az,rad,word,mode,sv,kind,weight,dx,dy,dz,old,pv,pdf,cosine,bsdf,power,*stable=f
            if pv:
                converted=value(bsdf)*value(cosine)/value(pdf)/(value(eta)**2 if mode else 1)
                assert sv and kind==1 and 0<=converted<=value(weight) and 0<=value(power)<=value(weight)
                counts['packets']+=1
                counts['recovered']+=not old and value(weight)>0
            if stable[0]:
                valid,x,y,z,sw,sk,mass,cosine,bsdf,power,atomic=stable
                assert sv and [x,y,z]==[dx,dy,dz] and sw==weight and sk==kind and not atomic
                converted=value(bsdf)*value(cosine)/value(mass)/(value(eta)**2 if mode and sk==1 else 1)
                assert 0<=converted<=value(weight) and 0<=value(power)<=value(weight)
            if alpha==0x393504f4 and eta==0x3f800001:
                assert not old and pv and stable[0]
                counts['target']+=1
        else:raise RuntimeError('unknown row')
    assert counts['target']==4 and counts['singleton'] and counts['geometry']
    print(f'PASS: {counts}',flush=True)
    for source in args.source:
        subprocess.run([str(args.oracle),'--check',str(source/'verified_scaled_transmission_program.h')],check=True)
    cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='scaled-transmission-') as tmp:
        for i,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(tmp)/f'replay-{i}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math','-ffp-contract=off',
                    '-I',str(source),str(Path(__file__).with_name('scaled_transmission_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0
if __name__=='__main__':raise SystemExit(main())
