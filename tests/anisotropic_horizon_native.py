#!/usr/bin/env python3
"""Ideal and rounded reflection-horizon certificates and transmission-only events."""
import argparse
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import tempfile

def value(x):return Fraction(struct.unpack('<f',struct.pack('<I',x))[0])
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args()
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    accepted=recovered=preserved=unresolved=0
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()));preserved+=f[9]!=0
        if f[9]:assert f[10]==f[9]
        if not f[11]:
            if f[3]==0x3f19999a and f[6]==0x3f64f92e and 0x3ee4f92a<=f[8]<=0x3ee4f92e:
                v,h=list(map(value,f[3:6])),list(map(value,f[6:9]))
                z=2*sum(a*b for a,b in zip(v,h))*h[2]-v[2]
                assert z<=0 and f[9]==0 and f[10]==0
                unresolved+=1
            continue
        accepted+=1;recovered+=f[9]==0;assert f[10]==(f[9] or 3)
        v,h=list(map(value,f[3:6])),list(map(value,f[6:9]));dot=sum(a*b for a,b in zip(v,h))
        ideal=[2*dot*x-y for x,y in zip(h,v)];raw=list(map(value,f[12:15]))
        nl,nu,zl,zu=map(value,f[15:19]);t=list(map(value,f[19:22]));slots=f[22:35]
        assert zl<=ideal[2]<=zu<=0 and zl<=raw[2]<=zu
        assert 1-Fraction(1,2048)<=nl<=sum(x*x for x in raw)<=nu<=1+Fraction(1,2048)
        assert t[2]<0 and abs(sum(x*x for x in t)-1)<=Fraction(1,2048)
        assert slots[:3]==f[:3] and slots[4:7]==f[3:6] and slots[7:10]==[0,0,0]
        assert slots[10:12]==f[19:21] and slots[12]==(f[21]^0x80000000)
        k,wr,wt=f[35:38];assert k==0 and wr==0 and 0<=value(wt)<=1
        for i in range(3):
            s=f[38+4*i:42+4*i];assert s[:3]==f[19:22] and s[3]==wt
    assert accepted>5 and recovered>5 and preserved>10 and unresolved==5
    with tempfile.TemporaryDirectory() as td:
        for si,source in enumerate(args.source):
            subprocess.run([str(args.oracle),'--check',str(source/'verified_reflection_horizon_program.h')],check=True)
            sources=[source/(n+'.c') for n in ['verified_float','verified_math','verified_bounds','verified_ranges',
                'verified_fixed','verified_normal','verified_direction','verified_single_power','verified_local_geometry']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(td)/f'replay-{si}-{name}'
                subprocess.run(['cc','-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math',
                    '-ffp-contract=off','-I',str(source),str(Path(__file__).with_name('anisotropic_horizon_replay.c')),
                    *map(str,sources),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {accepted} certified horizon proposals, {recovered} recovered, {preserved} prior preserved, {unresolved} unresolved horizon cases')
if __name__=='__main__':main()
