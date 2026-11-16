#!/usr/bin/env python3
"""Replay exact Lean expanded-input cell certificates against both native trees."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc:return 77
    with tempfile.TemporaryDirectory(prefix='expanded-normal-') as tmp:
        work=Path(tmp)
        rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
        for j,source in enumerate(args.source):
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'expanded-{j}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror',
                    '-fno-fast-math','-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('expanded_normal_replay.c')),
                    *[str(source/name) for name in ['verified_float.c','verified_bounds.c',
                        'verified_ranges.c','verified_fixed.c','verified_normal.c']],
                    '-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':
    raise SystemExit(main())
