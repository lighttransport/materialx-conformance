#!/usr/bin/env python3
"""Prepared arbitrary-view anisotropic single-scattering conditional power."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

def value(x):return Fraction(struct.unpack('<f',struct.pack('<I',x))[0])
def finite(x):return (x&0x7fffffff)<0x7f800000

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
    def ideal(f):
        ax,ay,eta,ch,vx,vy,cv,rx,ry,cr,tx,ty,ct=map(exact,f[:13])
        disc=1-eta**2*(1-ch**2)
        if disc<=0:F=mp.mpf(1)
        else:
            cost=mp.sqrt(disc);rs=(eta*ch-cost)/(eta*ch+cost);rp=(ch-eta*cost)/(ch+eta*cost)
            F=(rs*rs+rp*rp)/2
        rootv=mp.sqrt((ax*vx)**2+(ay*vy)**2+cv**2)
        def mask(x,y,c):
            if c<=0:return mp.mpf(0)
            root=mp.sqrt((ax*x)**2+(ay*y)**2+c*c)
            return c*(cv+rootv)/(cv*root+c*rootv)
        return F*mask(rx,ry,cr),(1-F)*mask(tx,ty,ct)
    count=powers=proposals=uncertified=0;views=set();alphas=set()
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()));assert len(f)==34
        if f[18]:
            assert all(map(finite,f[:18]))
            F,mr,mt,r,t=map(value,f[13:18]);budget,common,ar,at=map(value,f[19:23])
            assert 0<=F<=1 and 0<=mr and 0<=mt and 0<=r and 0<=t
            assert 0<=budget<=1 and 0<=common<=1 and 0<=ar and 0<=at and ar+at<=budget
            assert ar<=common*min(r,Fraction(1))<=r and at<=common*min(t,Fraction(1))<=t
            powers+=1
        if f[23]:
            assert f[18]
            R,T=ideal(f)
            assert R>=-mp.mpf('1e-100') and T>=-mp.mpf('1e-100') and R+T<=1+mp.mpf('1e-100')
            assert exact(f[27])<=R<=exact(f[28]) and exact(f[29])<=T<=exact(f[30])
            assert value(f[28])-value(f[27])<=Fraction(1,65536) and value(f[30])-value(f[29])<=Fraction(1,65536)
            assert abs(exact(f[16])-R)<=mp.mpf(1)/65536 and abs(exact(f[17])-T)<=mp.mpf(1)/65536
            assert exact(f[21])+exact(f[22])<=R+T+mp.mpf(1)/32768
            k,wr,wt=f[24:27];p=Fraction(k,2**24)
            assert 0<=k<=2**24 and p*value(wr)+(1-p)*value(wt)<=value(f[21])+value(f[22])<=1
            for w,weight in zip([0,0x80000000,0xffffffff],f[31:34]):
                raw=value(wr if (w>>8)<k else wt)
                assert value(weight)==min(raw,Fraction(1)) and 0<=value(weight)<=1
            views.add(tuple(f[4:7]));alphas.add(tuple(f[:2]));proposals+=1
        uncertified+=bool(f[18] and not f[23]);count+=1
    assert proposals and len(views)>1 and len(alphas)>1
    print(f'PASS: {count} rows, {powers} non-amplifying allocations, {proposals} 120-digit certified conditional proposals, {uncertified} explicit certificate failures; {len(views)} views/{len(alphas)} roughness pairs',flush=True)
    for source in args.source:subprocess.run([str(args.oracle),'--check',str(source/'verified_anisotropic_single_program.h')],check=True)
    cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='anisotropic-single-') as tmp:
        for i,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c','verified_single_power.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(tmp)/f'replay-{i}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math','-ffp-contract=off',
                    '-I',str(source),str(Path(__file__).with_name('anisotropic_single_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0
if __name__=='__main__':raise SystemExit(main())
