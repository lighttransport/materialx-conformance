#!/usr/bin/env python3
"""Certified TIR versus numerical failure, including a critical-angle sweep."""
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
    accepted=recovered=preserved=uncertain=0
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()));preserved+=f[9]
        if f[9]:assert f[10]==1
        if not f[11]:
            if f[2]==0x3fa00000 and f[3]==0x3f4ccccd and 0x3f199992<=f[5]<=0x3f1999a2 and not f[9] and 1-value(f[2])**2*(1-value(f[5])**2)<=0:uncertain+=1
            continue
        accepted+=1;recovered+=not f[9]
        assert f[10]==(1 if f[9] else 2)
        lo,hi=map(value,f[12:14]);r=list(map(value,f[14:17]));slots=f[17:30]
        d=1-value(f[2])**2*(1-value(slots[3])**2)
        assert lo<=d<=hi<=0
        assert r[2]>0 and abs(sum(x*x for x in r)-1)<=Fraction(1,2048)
        assert slots[:3]==f[:3] and slots[4:7]==f[3:6] and slots[7:10]==f[14:17]
        assert slots[10:]==[0,0,0x80000000]
        k,wr,wt=f[30:33];assert k==2**24 and wt==0 and 0<=value(wr)<=1
        for i in range(3):
            s=f[33+4*i:37+4*i];assert s[:3]==f[14:17] and s[3]==wr
    assert accepted>5 and recovered>5 and preserved>10 and uncertain>0
    with tempfile.TemporaryDirectory() as td:
        for si,source in enumerate(args.source):
            sources=[source/(n+'.c') for n in ['verified_float','verified_math','verified_bounds','verified_ranges',
                'verified_fixed','verified_normal','verified_direction','verified_single_power','verified_local_geometry']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(td)/f'replay-{si}-{name}'
                subprocess.run(['cc','-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math',
                    '-ffp-contract=off','-I',str(source),str(Path(__file__).with_name('anisotropic_tir_replay.c')),
                    *map(str,sources),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {accepted} certified TIR, {recovered} recovered, {preserved} regular preserved, {uncertain} critical rejections')
if __name__=='__main__':main()
