#!/usr/bin/env python3
"""Sweep mtlx_verified_sincos over binary32 inputs against MPFR (2^-20 bound).

--stride 1 checks all 2^32 inputs; larger strides give a quick sampled sweep.
--program noise_rotation_verified.c runs the noise-rotation bound check instead.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',action='append',required=True)
    ap.add_argument('--stride',type=int,default=1)
    ap.add_argument('--program',default='verified_sincos_exhaustive.c')
    ap.add_argument('--threads',type=int,default=min(os.cpu_count() or 1,64))
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc:
        return 77
    with tempfile.TemporaryDirectory(prefix='verified-sincos-ex-') as tmp:
        for index,source in enumerate(args.source):
            source=Path(source)
            binary=Path(tmp)/f'sweep{index}'
            subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-fno-fast-math',
                '-frounding-math','-ffp-contract=off','-pthread','-D_GNU_SOURCE','-I',str(source),
                str(Path(__file__).with_name(args.program)),
                str(source/'verified_float.c'),
                *([] if args.program=='verified_sincos_ftz.c' else [str(source/'verified_math.c')]),
                '-lmpfr','-lgmp','-lm','-o',str(binary)],check=True)
            print(f'{source}:',flush=True)
            argv=[str(binary)]
            if args.program=='verified_sincos_exhaustive.c':
                argv+=[str(args.threads),str(args.stride)]
            elif args.program=='verified_sincos_ftz.c':
                argv+=[str(args.threads)]
            result=subprocess.run(argv)
            if result.returncode:
                return result.returncode
    return 0


if __name__=='__main__':
    raise SystemExit(main())
