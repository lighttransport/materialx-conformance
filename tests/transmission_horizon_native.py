#!/usr/bin/env python3
"""Non-TIR above-horizon transmission: positive norm, certified sign, R-only event."""
import argparse
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import tempfile
import mpmath as mp

def value(x):return Fraction(struct.unpack('<f',struct.pack('<I',x))[0])
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();mp.mp.dps=120
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    def exact(x):
        q=value(x);return mp.mpf(q.numerator)/q.denominator
    accepted=preserved=unresolved=0
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()));preserved+=f[9]
        if f[9]:assert f[10]==1
        if (f[2]&0x7fffffff)>=0x7f800000:
            assert not f[11]
            continue
        e=exact(f[2]);c=exact(f[-1]);v=list(map(exact,f[3:6]));h=list(map(exact,f[6:9]));disc=1-e*e*(1-c*c)
        raw=None
        if disc>0:raw=[(e*c-mp.sqrt(disc))*a-e*b for a,b in zip(h,v)]
        if not f[11]:
            if f[6]==0x3f7aee32 and not f[10] and raw is not None and raw[2]>=0:unresolved+=1
            continue
        accepted+=1;assert f[9]==0 and f[10]==2 and raw is not None and disc>0
        r,t=list(map(value,f[12:15])),list(map(value,f[15:18]));dl,du,ql,qu,nl,nu,zl,zu=map(exact,f[18:26])
        q=sum(x*x for x in raw);assert 0<dl<=disc<=du and 0<ql<=q<=qu and 0<=zl<=raw[2]<=zu
        assert t[2]>=0 and abs(sum(x*x for x in t)-1)<=Fraction(1,32768)
        assert nl<=mp.mpf(sum(x*x for x in t).numerator)/sum(x*x for x in t).denominator<=nu
        assert r[2]>0 and abs(sum(x*x for x in r)-1)<=Fraction(1,2048)
        slots=f[26:39];assert slots[:3]==f[:3] and slots[3]==f[-1] and slots[4:7]==f[3:6] and slots[7:10]==f[12:15] and slots[10:]==[0,0,0x80000000]
        k,wr,wt=f[39:42];assert k==2**24 and wt==0 and 0<=value(wr)<=1
        ax,ay=map(exact,f[:2]);vx,vy,cv=v;rx,ry,cr=map(exact,f[12:15]);rv=mp.sqrt((ax*vx)**2+(ay*vy)**2+cv**2);rr=mp.sqrt((ax*rx)**2+(ay*ry)**2+cr**2)
        mask=cr*(cv+rv)/(cv*rr+cr*rv);cost=mp.sqrt(disc);fresnel=(((e*c-cost)/(e*c+cost))**2+((c-e*cost)/(c+e*cost))**2)/2
        assert exact(wr)<=fresnel*mask+mp.mpf(1)/65536
        for i in range(3):s=f[42+4*i:46+4*i];assert s[:3]==f[12:15] and s[3]==wr
    assert accepted>5 and preserved>10 and unresolved>0
    with tempfile.TemporaryDirectory() as td:
        for si,source in enumerate(args.source):
            subprocess.run([str(args.oracle),'--check',str(source/'verified_transmission_horizon_program.h')],check=True)
            sources=[source/(n+'.c') for n in ['verified_float','verified_math','verified_bounds','verified_ranges','verified_fixed','verified_normal','verified_direction','verified_single_power','verified_local_geometry']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(td)/f'replay-{si}-{name}'
                subprocess.run(['cc','-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math','-ffp-contract=off','-I',str(source),str(Path(__file__).with_name('transmission_horizon_replay.c')),*map(str,sources),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {accepted} certified R-only proposals, {preserved} preserved, {unresolved} unresolved positive-point horizon cases')
if __name__=='__main__':main()
