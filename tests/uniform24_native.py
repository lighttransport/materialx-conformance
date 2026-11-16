#!/usr/bin/env python3
"""Exact binary32 grid encodings, complete native grid and original PCG mapping."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    for line in rows.decode().splitlines():
        word,encoding=map(int,line.split())
        target=Fraction(word>>8,2**24)
        decoded=Fraction(struct.unpack('<f',struct.pack('<I',encoding))[0])
        if decoded!=target or encoding&0x80000000:raise RuntimeError('exact uniform24 encoding mismatch')
    print('PASS: independent exact word/grid decoding',flush=True)
    with tempfile.TemporaryDirectory(prefix='uniform24-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'uniform24-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('uniform24_replay.c')),
                    *[str(source/name) for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                        'verified_fixed.c','verified_normal.c']],'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
