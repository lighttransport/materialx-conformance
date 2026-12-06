#!/usr/bin/env python3
"""Check whole-interval primitive model bits and directed high-precision samples."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc: return 77
    with tempfile.TemporaryDirectory(prefix='verified-ranges-') as tmp:
        work=Path(tmp); rows=work/'rows.txt'
        with rows.open('wb') as stream:
            subprocess.run([str(args.oracle)],stdout=stream,check=True)
        for index,source in enumerate(args.source):
            binary=work/f'ranges{index}'
            subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-fno-fast-math',
                '-frounding-math','-ffp-contract=off','-I',str(source),
                str(Path(__file__).with_name('verified_ranges_replay.c')),
                str(source/'verified_float.c'),str(source/'verified_bounds.c'),str(source/'verified_ranges.c'),
                '-lmpfr','-lgmp','-lm','-o',str(binary)],check=True)
            with rows.open('rb') as stream:
                subprocess.run([str(binary)],stdin=stream,check=True)
    return 0

if __name__=='__main__':
    raise SystemExit(main())
