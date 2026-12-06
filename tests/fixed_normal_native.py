#!/usr/bin/env python3
"""Replay the fixed normal certificate factory against its exact Lean cell/partition model."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import mpmath as mp
from verified_normal_native import density
from normal_albedo_certificate import value


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    ap.add_argument('--check-full',action='store_true')
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    full=None
    if args.check_full:
        result=subprocess.check_output([str(args.oracle),'--certificate','1065353216','1056964608','15'],text=True).split()
        if len(result)!=4 or result[0]!='CERTIFIED' or int(result[1])!=32768:
            raise RuntimeError('Lean rejected the full fixed certificate')
        full=tuple(map(int,result[2:]))
        print(f'PASS: Lean recomputed 32768 cells, fixed bounds={full}',flush=True)
    scale=2**48
    with tempfile.TemporaryDirectory(prefix='fixed-normal-') as tmp:
        work=Path(tmp);rows=work/'rows.txt'
        with rows.open('wb') as stream:subprocess.run([str(args.oracle)],stdout=stream,check=True)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_bounds.c','verified_ranges.c',
                'verified_fixed.c','verified_normal.c']]
            for sanitize in [False,True]:
                binary=work/f'replay-{index}-{sanitize}'
                flags=['-fsanitize=undefined','-fno-sanitize-recover=all'] if sanitize else []
                subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off',*flags,'-I',str(source),
                    str(Path(__file__).with_name('fixed_normal_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                with rows.open('rb') as stream:subprocess.run([str(binary)],stdin=stream,check=True)
                # A genuine narrow full integral, with the same integer accumulation
                # independently reconstructed from the old raw interval proposer.
                if sanitize:continue
                propose=work/f'propose-{index}'
                subprocess.run([cc,'-std=c11','-O2','-fno-fast-math','-frounding-math','-ffp-contract=off',
                    '-I',str(source),str(Path(__file__).with_name('normal_partition_propose.c')),
                    *map(str,inputs[:3]),'-lm','-o',str(propose)],check=True)
                previous=None
                for depth in [14,15]:
                    fields=list(map(int,subprocess.check_output([str(binary),str(depth)],text=True).split()))
                    cells,fallback,valid,lo,hi,certified,upper_bits=fields
                    decoded=Fraction(struct.unpack('<f',struct.pack('<I',upper_bits))[0])
                    if decoded<Fraction(hi,scale):raise RuntimeError('binary32 upper is below certified upper')
                    if upper_bits and Fraction(struct.unpack('<f',struct.pack('<I',upper_bits-1))[0])>=Fraction(hi,scale):
                        raise RuntimeError('binary32 upper is not minimal')
                    if cells!=2**depth or valid!=1 or not 0<=lo<=hi<=scale or certified!=(depth==15):
                        raise RuntimeError(f'invalid full certificate: {fields}')
                    raw=subprocess.check_output([str(propose),'1065353216','1056964608',str(depth)],text=True)
                    lower=upper=reject=0
                    for line in raw.splitlines():
                        a,b,accepted,dl,du=map(int,line.split());x,y=value(a),value(b)
                        cap=(y*y-x*x)*scale
                        if cap.denominator!=1:raise RuntimeError('cell cap is not exact')
                        cap=int(cap)
                        if accepted:
                            l=min(Fraction(cap),max(Fraction(0),(y-x)*value(dl)*scale))
                            u=min(Fraction(cap),max(Fraction(0),(y-x)*value(du)*scale))
                            lower+=l.numerator//l.denominator
                            upper+=-(-u.numerator//u.denominator)
                        else:upper+=cap;reject+=1
                    if depth==15 and full is not None and (lo,hi)!=full:raise RuntimeError('native/Lean full fixed certificate mismatch')
                    if (lo,hi,fallback)!=(lower,upper,reject):raise RuntimeError('full fixed sum differs from independent proposal sum')
                    if previous and (lo<previous[0] or hi>previous[1]):raise RuntimeError('refinement failed to tighten')
                    previous=(lo,hi)
                    mp.mp.dps=100
                    integral=mp.quad(lambda t:density(t,mp.mpf(1),mp.mpf(1)/2),[0,mp.sqrt(mp.mpf(1)/2),1])
                    if not mp.mpf(lo)/scale<=integral<=mp.mpf(hi)/scale:raise RuntimeError('independent real integral outside')
                    print(f'PASS: {source.name} depth={depth}, cells={cells}, fallback={fallback}, certified={certified}, width={(hi-lo)/scale:.12g}; exact sum and 100-digit integral checked')
    return 0

if __name__=='__main__':raise SystemExit(main())
