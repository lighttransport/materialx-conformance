#!/usr/bin/env python3
"""Check a genuine narrow whole-integral certificate, not sampled quadrature."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import mpmath as mp
from verified_normal_native import density


def value(bits):
    return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--checker',type=Path,required=True)
    ap.add_argument('--source',type=Path,required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc: return 77
    subprocess.run([str(args.checker)],check=True)
    with tempfile.TemporaryDirectory(prefix='normal-albedo-certificate-') as tmp:
        work=Path(tmp); binary=work/'propose'
        source=args.source
        subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-fno-fast-math',
            '-frounding-math','-ffp-contract=off','-I',str(source),
            str(Path(__file__).with_name('normal_partition_propose.c')),
            str(source/'verified_float.c'),str(source/'verified_bounds.c'),str(source/'verified_ranges.c'),
            '-lm','-o',str(binary)],check=True)
        bounds=[]
        for depth in [14,15]:
            rows=subprocess.check_output([str(binary),'1065353216','1056964608',str(depth)],text=True)
            lower=upper=Fraction(0); rejected=0; previous=0; stops=[]
            for line in rows.splitlines():
                a,b,valid,lo,hi=map(int,line.split())
                if a!=previous or value(a)>value(b): raise RuntimeError('invalid proposal coverage')
                x,y=value(a),value(b); mass=y*y-x*x
                if valid:
                    lower+=max(Fraction(0),(y-x)*value(lo))
                    upper+=min(mass,(y-x)*value(hi))
                else:
                    upper+=mass; rejected+=1
                previous=b;stops.append(str(b))
            if previous!=1065353216 or len(stops)!=2**depth: raise RuntimeError('incomplete proposal')
            bounds.append((lower,upper))
            if depth==14:
                if upper-lower<=Fraction(1,5000): raise RuntimeError('coarse proposal unexpectedly narrow')
                continue
            if not Fraction(1,2)<lower<=upper<Fraction(9,10) or upper-lower>Fraction(1,5000):
                raise RuntimeError('refined proposal is not a genuine narrow enclosure')
            if rejected==0 or rejected>=len(stops)//100: raise RuntimeError('unexpected fallback coverage')
            path=work/'stops.txt';path.write_text('\n'.join(stops)+'\n')
            result=subprocess.check_output([str(args.checker),'1065353216','1056964608',str(path)],
                text=True)
            fields=result.split()
            if len(fields)!=5 or fields[0]!='CERTIFIED' or int(fields[1])!=len(stops):
                raise RuntimeError(f'checker failed to certify: {result}')
            # The checker uses explicit num/den tokens for exact comparison.
            actual=tuple(Fraction(x) for x in fields[2:])
            if actual!=(lower,upper,upper-lower): raise RuntimeError('native proposal/Lean exact sum mismatch')
            for precision in [80,140]:
                mp.mp.dps=precision
                exact=mp.quad(lambda t:density(t,mp.mpf(1),mp.mpf(1)/2),
                    [0,mp.sqrt(mp.mpf(1)/2),1])
                if not mp.mpf(lower.numerator)/lower.denominator<=exact<=mp.mpf(upper.numerator)/upper.denominator:
                    raise RuntimeError('independent real integral outside certificate')
            print(f'PASS: {len(stops)} checked cells, {rejected} analytic fallback, width={float(upper-lower):.12g}; 80/140-digit integral inside')
        if bounds[1][0]<bounds[0][0] or bounds[1][1]>bounds[0][1]:
            raise RuntimeError('refinement did not tighten the enclosure')
    return 0

if __name__=='__main__':
    raise SystemExit(main())
