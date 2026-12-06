#!/usr/bin/env python3
"""Replay downward joint factors and check exact budgets with an explicit reserve."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def number(bits):
    return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def check(upper,reserve,lo,hi):
    u,r,l,h=map(number,[upper,reserve,lo,hi]);ratio=(1-r)/u
    if not 0<=l<=ratio<=h or l*u+r>1:
        raise RuntimeError('shared factor violates exact ratio/budget')
    # Reflection and transmission receive the SAME factor. The split is arbitrary.
    for f in [Fraction(0),Fraction(1,7),Fraction(1,2),Fraction(6,7),Fraction(1)]:
        reflection=u*f;transmission=u*(1-f)
        if l*reflection+l*transmission+r>1:raise RuntimeError('joint R/T budget exceeded')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='joint-factor-') as tmp:
        work=Path(tmp);rows=work/'rows.txt'
        with rows.open('wb') as out:subprocess.run([str(args.oracle)],stdout=out,check=True)
        accepted=0
        for row in rows.read_text().splitlines():
            upper,reserve,valid,lo,hi=map(int,row.split())
            if valid:check(upper,reserve,lo,hi);accepted+=1
        if accepted<500:raise RuntimeError('insufficient accepted factor coverage')
        print(f'PASS: {accepted} exact rational shared-factor/reserve budgets',flush=True)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c']]
            for sanitize in [False,True]:
                binary=work/f'factor-{index}-{sanitize}'
                flags=['-fsanitize=undefined','-fno-sanitize-recover=all'] if sanitize else []
                subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off',*flags,'-I',str(source),
                    str(Path(__file__).with_name('joint_factor_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                with rows.open('rb') as stream:subprocess.run([str(binary)],stdin=stream,check=True)
                output=subprocess.check_output([str(binary),'--factory'],text=True)
                count=0
                for line in output.splitlines():
                    check(*map(int,line.split()));count+=1
                if count!=6:raise RuntimeError('missing certified factory factors')
                print(f'PASS: source {index}, UBSan={sanitize}, six genuine full-certificate factors and malformed/coarse rejection',flush=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
