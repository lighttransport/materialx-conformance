#!/usr/bin/env python3
"""Exact eta=1 atom routing before roughness/half evaluation; preserve other eta."""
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
    atoms=preserved=invalid=0;views=set();independence={};adjacent=0
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()));prior,selected=f[9:11]
        if not selected:invalid+=1;continue
        if selected==2:
            atoms+=1;assert f[2]==0x3f800000 and prior==0;views.add(tuple(f[3:6]))
            norm=sum(value(x)**2 for x in f[3:6]);assert abs(norm-1)<=Fraction(1,1048576)
            expected=[0,1,0x3f800000,2,*[x^0x80000000 for x in f[3:6]],0x3f800000]
            for i in range(3):assert f[11+8*i:19+8*i]==expected
            key=tuple(f[3:6]);output=f[11:];assert key not in independence or independence[key]==output;independence[key]=output
        else:
            preserved+=1;assert f[2]!=0x3f800000 and prior>0
            adjacent+=f[2] in (0x3f7fffff,0x3f800001)
            for i in range(3):
                e=f[11+8*i:19+8*i];assert e[1:3]==[0,0] and 0<=value(e[7])<=1
    assert atoms>40 and preserved>5 and invalid>0 and len(views)==7 and adjacent>0
    with tempfile.TemporaryDirectory() as td:
        for si,source in enumerate(args.source):
            sources=[source/(n+'.c') for n in ['verified_float','verified_math','verified_bounds','verified_ranges',
                'verified_fixed','verified_normal','verified_direction','verified_single_power','verified_local_geometry']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(td)/f'replay-{si}-{name}'
                subprocess.run(['cc','-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math','-frounding-math',
                    '-ffp-contract=off','-I',str(source),str(Path(__file__).with_name('anisotropic_matched_replay.c')),
                    *map(str,sources),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {atoms} unit atoms over {len(views)} views, {preserved} preserved, {invalid} invalid, {adjacent} adjacent-eta cases')
if __name__=='__main__':main()
