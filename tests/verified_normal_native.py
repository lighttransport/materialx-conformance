#!/usr/bin/env python3
"""Replay the generated normal-view GGX interval program and check real samples."""
import argparse
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import mpmath as mp


def number(bits):
    return mp.mpf(struct.unpack('<f',struct.pack('<I',bits))[0])


def density(t,a,eta):
    c=t/mp.sqrt(a*a+(1-a*a)*t*t)
    g=1-eta*eta*(1-c*c)
    def mask(z):
        return 0 if z<=0 else 2*z/(z+mp.sqrt(a*a+(1-a*a)*z*z))
    if g<=0:
        f=mp.mpf(1); mt=mp.mpf(0)
    else:
        cost=mp.sqrt(g)
        f=(((eta*c-cost)/(eta*c+cost))**2+((c-eta*cost)/(c+eta*cost))**2)/2
        mt=mask(eta*(1-c*c)+c*cost)
    return 2*t*(f*mask(2*c*c-1)+(1-f)*mt)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',action='append',type=Path,required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc: return 77
    mp.mp.dps=120
    with tempfile.TemporaryDirectory(prefix='verified-normal-') as tmp:
        work=Path(tmp); rows=work/'rows.txt'
        with rows.open('wb') as stream:
            subprocess.run([str(args.oracle),'--rows'],stdout=stream,check=True)
        samples=0
        for line in rows.read_text().splitlines():
            lo,hi,ab,eb,valid,rl,ru=map(int,line.split())
            if not valid: continue
            low,high=number(rl),number(ru)
            t0,t1=number(lo),number(hi)
            for t in [t0,(t0+t1)/2,t1]:
                x=density(t,number(ab),number(eb))
                if not low<=x<=high:
                    raise RuntimeError(f'GGX real sample outside enclosure: {line}')
                samples+=1
        for index,source in enumerate(args.source):
            subprocess.run([str(args.oracle),'--check',str(source/'verified_normal_program.h')],check=True)
            binary=work/f'normal{index}'
            subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-fno-fast-math',
                '-frounding-math','-ffp-contract=off','-I',str(source),
                str(Path(__file__).with_name('verified_normal_replay.c')),
                str(source/'verified_float.c'),str(source/'verified_bounds.c'),str(source/'verified_ranges.c'),
                '-lm','-o',str(binary)],check=True)
            with rows.open('rb') as stream:
                subprocess.run([str(binary)],stdin=stream,check=True)
        print(f'PASS: {samples} independent 120-digit GGX real samples in accepted intervals')
    return 0

if __name__=='__main__':
    raise SystemExit(main())
