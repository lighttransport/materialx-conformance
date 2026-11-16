#!/usr/bin/env python3
"""Checked transmission evaluation, 120-digit enclosures and paired power budgets."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def value(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    import mpmath as mp
    mp.mp.dps=120
    def exact(bits):
        q=value(bits);return mp.mpf(q.numerator)/q.denominator
    def inside(lo,hi,q):
        if not exact(lo)<=q<=exact(hi):raise RuntimeError(f'high precision value escaped enclosure: {lo} {hi} {mp.nstr(q,25)}')
    geo_count=eval_count=pair_count=world_count=0
    for line in rows.decode().splitlines():
        tag,*fields=line.split();f=list(map(int,fields))
        if tag=='T':
            if len(f)!=43:raise RuntimeError('transmission row shape')
            if f[13]:
                n=list(map(exact,f[4:7]));v=list(map(exact,f[7:10]));w=list(map(exact,f[10:13]));eta=exact(f[1])
                raw=[a+b/eta for a,b in zip(v,w)];h2=sum(x*x for x in raw);h=[x/mp.sqrt(h2) for x in raw]
                if sum(a*b for a,b in zip(n,h))<0:h=[-x for x in h]
                jac=-sum(a*b for a,b in zip(w,h))/(eta**2*h2)
                inside(f[19],f[20],jac);inside(f[19],f[20],exact(f[18]));geo_count+=1
            if f[21]:
                a,eta,nv,nl,nh,oh,ih,hraw2,h2,pg,glass=list(map(exact,f[32:43]))
                a2=a*a;d=1-h2+a2*h2;D=a2/(exact(0x40490fdb)*d*d)
                root=mp.sqrt(a2+(1-a2)*nv*nv);g1=2*nv/(nv+root)
                G=2*nv*nl/(nv*mp.sqrt(a2+(1-a2)*nl*nl)+nl*root)
                disc=1-eta**2*(1-oh**2)
                if disc<=0:F=mp.mpf(1)
                else:
                    cost=mp.sqrt(disc);rs=(eta*oh-cost)/(eta*oh+cost);rp=(oh-eta*cost)/(oh+eta*cost);F=(rs*rs+rp*rp)/2
                density=D*g1*oh/nv;jac=-ih/(eta*eta*hraw2);pdf=pg*density*jac
                bsdf=(G/g1)*glass*(1-F)*density*jac/nl;power=bsdf*nl/pdf
                for j,q in [(26,pdf),(28,bsdf),(30,power)]:inside(f[j],f[j+1],q)
                for j,k in [(26,22),(28,23),(30,24)]:inside(f[j],f[j+1],exact(f[k]))
                if f[18]!=f[25]:raise RuntimeError('prepared/full Jacobian drift')
                eval_count+=1
        elif tag=='P':
            budget,pdf,cosine,eta,mode,valid,bsdf,power=f
            if valid:
                converted=value(bsdf)*value(cosine)/value(pdf)/(value(eta)**2 if mode else 1)
                if not (0<=converted<=value(budget) and 0<=value(power)<=value(budget)):raise RuntimeError('packet exceeded exact/rounded budget')
                pair_count+=1
        elif tag=='W':
            factor,alpha,eta,nx,ny,nz,az,rad,branch,mode,sv,sk,sw,valid,pdf,cosine,bsdf,power=f
            if valid:
                converted=value(bsdf)*value(cosine)/value(pdf)/(value(eta)**2 if mode else 1)
                if not (sv and sk==1 and 0<=converted<=value(sw) and 0<=value(power)<=value(sw)):raise RuntimeError('world packet exceeded parent budget')
                world_count+=1
        else:raise RuntimeError('unknown row')
    print(f'PASS: {geo_count} geometry and {eval_count} evaluation 120-digit enclosures; {pair_count} exact power/radiance packets; {world_count} world packets',flush=True)
    for source in args.source:
        subprocess.run([str(args.oracle),'--check',str(source/'verified_transmission_program.h')],check=True)
    with tempfile.TemporaryDirectory(prefix='ndf-direction-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'direction-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('transmission_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
