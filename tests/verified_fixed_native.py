#!/usr/bin/env python3
"""Replay exact fixed-point quantization and overflow/width boundaries in native C."""
import argparse
from pathlib import Path
from fractions import Fraction
import struct
import shutil
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='verified-fixed-') as tmp:
        work=Path(tmp);rows=work/'rows.txt'
        with rows.open('wb') as stream:subprocess.run([str(args.oracle)],stdout=stream,check=True)
        conversions=0
        for line in rows.read_text().splitlines():
            fields=line.split()
            if fields[0]!='U':continue
            n,valid,bits=map(int,fields[1:]);conversions+=1
            if valid:
                exact=Fraction(n,2**48)
                decoded=Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])
                if decoded<exact:raise RuntimeError('converted upper is below its exact fixed value')
                if bits and Fraction(struct.unpack('<f',struct.pack('<I',bits-1))[0])>=exact:
                    raise RuntimeError('converted upper is not the least binary32 upper bound')
            elif n<=2**48 or bits!=0x7fc00000:raise RuntimeError('unexpected conversion rejection')
        if conversions<16000:raise RuntimeError('insufficient conversion coverage')
        print(f'PASS: {conversions} independent exact upper/minimality checks',flush=True)
        for index,source in enumerate(args.source):
            for sanitize in [False,True]:
                binary=work/f'fixed{index}-{sanitize}'
                flags=['-fsanitize=undefined','-fno-sanitize-recover=all'] if sanitize else []
                subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-Werror',*flags,
                    '-I',str(source),str(Path(__file__).with_name('verified_fixed_replay.c')),
                    str(source/'verified_fixed.c'),'-lm','-o',str(binary)],check=True)
                with rows.open('rb') as stream:subprocess.run([str(binary)],stdin=stream,check=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
