#!/usr/bin/env python3
"""Replay actual local candidate geometry against the executable Lean model."""
import argparse
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import tempfile

def value(x):
    return Fraction(struct.unpack('<f',struct.pack('<I',x))[0])
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args()
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    accepted=0;oblique=0;rejected=0
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()))
        if not f[9]:rejected+=1;continue
        accepted+=1;oblique+=f[3]!=0 or f[4]!=0
        r,t=list(map(value,f[10:13])),list(map(value,f[13:16]))
        assert r[2]>0 and t[2]<0
        assert abs(sum(x*x for x in r)-1)<=Fraction(1,2048)
        assert abs(sum(x*x for x in t)-1)<=Fraction(1,2048)
        slots=f[16:29]
        assert slots[:3]==f[:3] and slots[4:7]==f[3:6]
        assert slots[7:10]==f[10:13] and slots[10:12]==f[13:15]
        assert slots[12]==(f[15]^0x80000000)
        k,wr,wt=f[29:32]
        assert 0<=k<=2**24
        assert Fraction(k,2**24)*value(wr)+Fraction(2**24-k,2**24)*value(wt)<=1
        for i,word in enumerate([0,0x80000000,0xffffffff]):
            sample=f[32+4*i:36+4*i]
            assert sample[:3]==(f[10:13] if word//256<k else f[13:16])
            assert 0<=value(sample[3])<=1
    assert accepted>10 and oblique>0 and rejected>0
    with tempfile.TemporaryDirectory() as td:
        for si,source in enumerate(args.source):
            sources=[source/(n+'.c') for n in ['verified_float','verified_math','verified_bounds','verified_ranges',
                'verified_fixed','verified_normal','verified_direction','verified_single_power','verified_local_geometry']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(td)/f'replay-{si}-{name}'
                subprocess.run(['cc','-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math',
                    '-ffp-contract=off','-I',str(source),str(Path(__file__).with_name('anisotropic_local_replay.c')),
                    *map(str,sources),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {accepted} geometry certificates, {oblique} oblique views, {rejected} explicit rejections')
if __name__=='__main__':main()
