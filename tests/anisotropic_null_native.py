#!/usr/bin/env python3
"""Certified zero dielectric power is distinct from unresolved preparation."""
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
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    nulls=preserved=invalid=horizon_uncertain=critical_uncertain=0
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()));preserved+=f[9];invalid+=f[10]==0
        if f[9]:assert f[10]==1
        start=12
        if f[11]:
            nulls+=1;assert f[9]==0 and f[10]==2 and f[-1]==1
            nl,nu,zl,zu,dl,du=map(value,f[12:18]);raw=list(map(value,f[18:21]));c=value(f[21])
            v,h=list(map(value,f[3:6])),list(map(value,f[6:9]));dot=sum(a*b for a,b in zip(v,h));rz=2*dot*h[2]-v[2]
            d=1-value(f[2])**2*(1-c*c)
            assert zl<=rz<=zu<=0 and zl<=raw[2]<=zu and dl<=d<=du<=0
            assert 1-Fraction(1,2048)<=nl<=sum(x*x for x in raw)<=nu<=1+Fraction(1,2048)
            start=22
        if f[10]:
            for i in range(3):
                e=f[start+5*i:start+5*i+5];assert 0<=value(e[4])<=1
                if f[10]==2:assert e==[1,0,0,0,0]
                else:assert e[0]==0
        if not f[10] and f[-1]:
            v,h=list(map(value,f[3:6])),list(map(value,f[6:9]));dot=sum(a*b for a,b in zip(v,h));rz=2*dot*h[2]-v[2];d=1-value(f[2])**2*(1-dot*dot)
            if f[2]==0x40400000 and f[6]==0x3f64f92e and rz<=0 and d<=0:horizon_uncertain+=1
            if f[2]==0x3fa00000 and f[3]==0 and f[6]==0x3f4ccccd and rz<=0 and d<=0:critical_uncertain+=1
    assert nulls>5 and preserved>10 and invalid>0 and horizon_uncertain>0 and critical_uncertain>0
    with tempfile.TemporaryDirectory() as td:
        for si,source in enumerate(args.source):
            sources=[source/(n+'.c') for n in ['verified_float','verified_math','verified_bounds','verified_ranges',
                'verified_fixed','verified_normal','verified_direction','verified_single_power','verified_local_geometry']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(td)/f'replay-{si}-{name}'
                subprocess.run(['cc','-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math',
                    '-ffp-contract=off','-I',str(source),str(Path(__file__).with_name('anisotropic_null_replay.c')),
                    *map(str,sources),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {nulls} certified nulls, {preserved} preserved scatter proposals, {invalid} unresolved; boundary rejections {horizon_uncertain}/{critical_uncertain}')
if __name__=='__main__':main()
