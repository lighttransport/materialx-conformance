#!/usr/bin/env python3
"""Checked reflection and typed surface packets with 120-digit and rational bounds."""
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
    geo_count=packet_count=positive_rejections=0;mode_values={}
    for line in rows.decode().splitlines():
        tag,*fields=line.split();f=list(map(int,fields))
        if tag=='R':
            if len(f)!=38:raise RuntimeError('reflection row shape')
            if f[11]:
                n=list(map(exact,f[2:5]));v=list(map(exact,f[5:8]));w=list(map(exact,f[8:11]))
                raw=[a+b for a,b in zip(v,w)];h=[x/mp.sqrt(sum(y*y for y in raw)) for x in raw]
                if sum(a*b for a,b in zip(n,h))<0:h=[-x for x in h]
                jac=1/(4*sum(a*b for a,b in zip(v,h)))
                inside(f[17],f[18],jac);inside(f[17],f[18],exact(f[16]));geo_count+=1
            if f[19] or f[23]:
                a,eta,nv,nl,nh,oh,ih,hraw,h2,prob,glass=map(exact,f[27:38])
                a2=a*a;d=1-h2+a2*h2;D=a2/(exact(0x40490fdb)*d*d)
                G=2*nv*nl/(nv*mp.sqrt(a2+(1-a2)*nl*nl)+nl*mp.sqrt(a2+(1-a2)*nv*nv))
                disc=1-eta**2*(1-oh**2)
                if disc<=0:F=mp.mpf(1)
                else:
                    cost=mp.sqrt(disc);rs=(eta*oh-cost)/(eta*oh+cost);rp=(oh-eta*cost)/(oh+eta*cost);F=(rs*rs+rp*rp)/2
                if f[19]:inside(f[20],f[21],prob*D*nh/(4*oh));inside(f[20],f[21],exact(f[22]))
                if f[23]:inside(f[24],f[25],D*G*F/(4*nv*nl));inside(f[24],f[25],exact(f[26]))
        elif tag=='S':
            factor,alpha,eta,nx,ny,nz,az,rad,branch,mode,sv,sk,sw,valid,kind,atomic,density,cosine,coefficient,power=f
            if valid:
                scale=value(eta)**2 if mode and kind==1 else Fraction(1)
                converted=value(coefficient)*value(cosine)/value(density)/scale
                if not (sv and sk==kind and 0<=converted<=value(sw) and 0<=value(power)<=value(sw)):
                    raise RuntimeError('surface packet power bound failed')
                if atomic and not (kind==2 and eta==0x3f800000 and cosine==0x3f800000 and 0<value(density)<=1):
                    raise RuntimeError('atomic measure/tag failed')
                if not atomic and kind not in (0,1):raise RuntimeError('continuous tag failed')
                if kind!=1:
                    key=tuple(f[:9]);result=tuple(f[14:20])
                    if key in mode_values and mode_values[key]!=result:raise RuntimeError('reflection/delta transport mode drift')
                    mode_values[key]=result
                packet_count+=1
            elif sv and value(sw)>0:positive_rejections+=1
        else:raise RuntimeError('unknown row')
    print(f'PASS: {geo_count} reflection geometry 120-digit enclosures; {packet_count} exact mixed-measure packets; {positive_rejections} positive-parent rejections remain explicit',flush=True)
    for source in args.source:
        subprocess.run([str(args.oracle),'--check',str(source/'verified_surface_program.h')],check=True)
    with tempfile.TemporaryDirectory(prefix='ndf-direction-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'direction-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('surface_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
