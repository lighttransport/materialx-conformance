#!/usr/bin/env python3
"""Finite branch events: exact replay, rational mean bounds and exhaustive selectors."""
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
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    from fractions import Fraction
    import struct
    def value(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
    for line in rows.decode().splitlines():
        tag,*fields=line.split();xs=list(map(int,fields))
        if tag=='K':
            r,t,valid,k,wr,wt=xs
            if valid and not (0<=k<=2**24 and 0<=value(wr) and 0<=value(wt) and
                Fraction(k,2**24)*value(wr)+Fraction(2**24-k,2**24)*value(wt)<=value(r)+value(t)):
                raise RuntimeError('exact discrete kernel budget failed')
        elif tag=='E':
            f,a,eta,az,rad,branch,valid,k,wr,wt,weight,reflected,budget=xs
            if valid and not (0<=k<=2**24 and 0<=value(wr) and 0<=value(wt) and
                Fraction(k,2**24)*value(wr)+Fraction(2**24-k,2**24)*value(wt)<=value(budget) and
                reflected==int(branch//256<k) and weight==(wr if reflected else wt)):
                raise RuntimeError('exact physical event budget failed')
        else:raise RuntimeError('unknown row')
    with tempfile.TemporaryDirectory(prefix='ndf-direction-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'direction-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('branch_event_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
