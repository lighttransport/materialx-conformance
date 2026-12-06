#!/usr/bin/env python3
"""Replay exact-index atoms against Lean and exact rational direction/power laws."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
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
    accepted=0
    for line in rows.decode().splitlines():
        f=list(map(int,line.split()))
        assert len(f)==18
        if f[7]:
            assert f[8:11]==[x^0x80000000 for x in f[4:7]]
            assert f[12:15]==[2,0x3f800000,0x3f800000] and f[17]==1
            budget=min(value(f[0]),Fraction(1))
            assert value(f[11])==value(f[15])==value(f[16])==budget and 0<=budget<=1
            assert abs(sum(value(x)**2 for x in f[8:11])-1)<=Fraction(1,1048576)
            accepted+=1
    assert accepted
    cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='index-matched-') as tmp:
        for i,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for name,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=Path(tmp)/f'replay-{i}-{name}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('index_matched_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    print(f'PASS: {accepted} exact rational unit-mass/passivity checks')
    return 0
if __name__=='__main__':raise SystemExit(main())
