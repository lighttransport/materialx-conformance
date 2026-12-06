#!/usr/bin/env python3
"""Exact final-power scaling, nearest/even and concrete reserve policy replay."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def value(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
def unit(bits):
    if bits&0x7fffffff>=0x7f800000:return Fraction(0)
    return min(Fraction(1),max(Fraction(0),value(bits)))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='power-scale-') as tmp:
        work=Path(tmp);rows=work/'rows.txt'
        with rows.open('wb') as out:subprocess.run([str(args.oracle)],stdout=out,check=True)
        checked=0
        for line in rows.read_text().splitlines():
            row=line.split()
            if row[0]=='R':
                reserve,upper,lo,hi=map(int,row[1:]);f,r,u=map(value,[lo,reserve,upper])
                if r!=Fraction(1,2**23) or f*u+r>1:raise RuntimeError('incorrect factor/reserve policy')
                if (1+Fraction(1,2**24))*(1-r)+Fraction(1,2**150)>1:
                    raise RuntimeError('reserve does not cover final scaling roundoff')
                continue
            f,p,valid,result=map(int,row[1:])
            if not valid:
                if result!=0x7fc00000:raise RuntimeError('invalid factor did not reject')
                continue
            factor=value(f);projected=unit(p);actual=value(result);target=factor*projected
            if not 0<=actual<=factor or abs(actual-target)>Fraction(1,2**24)*target+Fraction(1,2**150):
                raise RuntimeError('rounded scale range/error failed')
            mag=result&0x7fffffff
            for neighbor in ([mag-1] if mag else [])+([mag+1] if mag<0x7f7fffff else []):
                error=abs(actual-target);other=abs(value(neighbor)-target)
                if error>other or (error==other and target!=actual and mag%2):
                    raise RuntimeError('scale is not nearest/even')
            checked+=1
        print(f'PASS: {checked} exact range, nearest/even and final-roundoff checks',flush=True)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c']]
            for sanitize in [False,True]:
                binary=work/f'scale-{index}-{sanitize}'
                flags=['-fsanitize=undefined','-fno-sanitize-recover=all'] if sanitize else []
                subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off',*flags,'-I',str(source),
                    str(Path(__file__).with_name('power_scale_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                with rows.open('rb') as stream:subprocess.run([str(binary)],stdin=stream,check=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
