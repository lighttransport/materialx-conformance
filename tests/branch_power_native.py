#!/usr/bin/env python3
"""Shared finite branch allocation: exact replay and rational budget checks."""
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
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    from fractions import Fraction
    import struct
    def value(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
    def projected(bits):
        if bits&0x7fffffff>=0x7f800000:return Fraction(0)
        return min(Fraction(1),max(Fraction(0),value(bits)))
    for line in rows.decode().splitlines():
        tag,f,a,e,az,rad,c,r,t,b,valid,af,ar,at=line.split()
        f,a,e,az,rad,c,r,t,b,valid,af,ar,at=map(int,[f,a,e,az,rad,c,r,t,b,valid,af,ar,at])
        if valid and not (0<=value(ar) and 0<=value(at) and value(ar)+value(at)<=value(b)
            and value(ar)<=value(af)*projected(r) and value(at)<=value(af)*projected(t)):
            raise RuntimeError('exact physical branch allocation budget failed')
    for source in args.source:
        subprocess.run([str(args.oracle),'--check',str(source/'verified_branch_power_program.h')],check=True)
    with tempfile.TemporaryDirectory(prefix='ndf-direction-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'direction-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('branch_power_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
