#!/usr/bin/env python3
"""Independent prepared Smith/Fresnel checks spanning the reflection horizon."""
import argparse
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import mpmath as mp


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake', required=True)
    p.add_argument('--lean-dir', type=Path, required=True)
    a = p.parse_args()
    r = subprocess.run([a.lake, 'env', 'lean', '--run', 'Check/PositiveMaskRange.lean'],
                       cwd=a.lean_dir, capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(r.stdout+r.stderr)
    mp.mp.dps = 100
    def value(bits):
        q = Fraction(struct.unpack('<f', struct.pack('<I', bits))[0])
        return mp.mpf(q.numerator)/q.denominator
    count = samples = 0
    for line in r.stdout.splitlines():
        if not line.startswith('H '):
            print(line, flush=True)
            continue
        z = list(map(int, line.split()[1:]))
        if len(z) != 11:
            raise RuntimeError('invalid horizon record')
        vx, vy, cv, x, y, zlo, zhi, lo, hi, jlo, jhi = map(value, z)
        ax, ay, eta, c = mp.mpf(1)/4, mp.mpf(3)/4, mp.mpf(1)/2, value(0x3f4ccccd)
        rv = mp.sqrt((ax*vx)**2+(ay*vy)**2+cv*cv)
        root = mp.sqrt(1-eta*eta*(1-c*c))
        f = (((eta*c-root)/(eta*c+root))**2+((c-eta*root)/(c+eta*root))**2)/2
        for zc in [zlo, zlo/2, mp.mpf(0), zhi/3, 2*zhi/3, zhi]:
            rl = mp.sqrt((ax*x)**2+(ay*y)**2+zc*zc)
            mask = mp.mpf(0) if zc <= 0 else zc*(cv+rv)/(cv*rl+zc*rv)
            joint = f*mask+(1-f)  # Transmission (0,0,1) has mask exactly one.
            if not lo <= mask <= hi or not jlo <= joint <= jhi:
                raise RuntimeError('horizon mask or complete response escaped refined bounds')
            samples += 1
        count += 1
    if (count, samples) != (12, 72):
        raise RuntimeError('missing horizon coverage')
    print(f'PASS: 100-digit prepared horizon masks/responses={samples}, cases={count}')


if __name__ == '__main__':
    main()
