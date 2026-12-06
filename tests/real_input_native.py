#!/usr/bin/env python3
"""Check the real-input rational bridge at exact native RNE rounding boundaries.
All binary64 payloads represent the original rational exactly; no binary64
arithmetic or multi-stage sampler is claimed verified by this test.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def f32(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='real-input-') as tmp:
        work=Path(tmp);raw=work/'rational.txt';rows=work/'native.txt'
        with raw.open('wb') as stream:subprocess.run([str(args.oracle)],stdout=stream,check=True)
        count=ties=0;unique=set()
        with rows.open('w') as out:
            for line in raw.read_text().splitlines():
                numerator,denominator,bits=map(int,line.split());q=Fraction(numerator,denominator)
                if not 0<=q<=1:raise RuntimeError('input outside unit domain')
                exact64=float(q)
                if Fraction(exact64)!=q:raise RuntimeError('binary64 input is not exact')
                value=f32(bits);error=abs(value-q)
                for neighbor in ([bits-1] if bits else [])+([bits+1] if bits<0x3f800000 else []):
                    other=abs(f32(neighbor)-q)
                    if error>other:raise RuntimeError('oracle is not nearest')
                    if error==other and q!=value:
                        ties+=1
                        if bits%2:raise RuntimeError('oracle did not choose the even midpoint')
                payload=struct.unpack('<Q',struct.pack('<d',exact64))[0]
                out.write(f'{payload} {bits}\n');count+=1;unique.add(q)
        if count<8000 or ties<500 or len(unique)<5000:raise RuntimeError('insufficient rounding-boundary coverage')
        print(f'PASS: {count} exact rational/direct-input cases, {ties} midpoint ties, {len(unique)} distinct inputs; nearest/even checked independently',flush=True)
        for index,source in enumerate(args.source):
            for sanitize in [False,True]:
                binary=work/f'input-{index}-{sanitize}'
                flags=['-fsanitize=undefined','-fno-sanitize-recover=all'] if sanitize else []
                subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off',*flags,'-I',str(source),
                    str(Path(__file__).with_name('real_input_replay.c')),str(source/'verified_float.c'),'-lm','-o',str(binary)],check=True)
                with rows.open('rb') as stream:subprocess.run([str(binary)],stdin=stream,check=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
