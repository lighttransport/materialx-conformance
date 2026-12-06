#!/usr/bin/env python3
"""Replay the exact Lean binary32 oracle through strict native primitives."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',action='append',required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc:
        return 77
    with tempfile.TemporaryDirectory(prefix='binary32-native-') as tmp:
        rows=Path(tmp)/'rows.txt'
        with rows.open('wb') as stream:
            subprocess.run([str(args.oracle)],stdout=stream,check=True)
        for index,source in enumerate(args.source):
            binary=Path(tmp)/f'replay{index}'
            subprocess.run([cc,'-std=c11','-O2','-fno-fast-math','-frounding-math',
                '-ffp-contract=off','-I',source,
                str(Path(__file__).with_name('verified_float_replay.c')),
                str(Path(source)/'verified_float.c'),'-lm','-o',str(binary)],check=True)
            with rows.open('rb') as stream:
                result=subprocess.run([str(binary)],stdin=stream)
            if result.returncode:
                return result.returncode
    return 0

if __name__=='__main__':
    raise SystemExit(main())
