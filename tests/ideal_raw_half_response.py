#!/usr/bin/env python3
"""Independent actual-response checks for normalization-free pointwise bounds."""
import argparse
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import mpmath as mp


def value(bits):
    q = Fraction(struct.unpack('<f', struct.pack('<I', bits))[0])
    return mp.mpf(q.numerator) / q.denominator


def normalize(vector):
    length = mp.sqrt(sum(x*x for x in vector))
    return [x/length for x in vector]


def response(ax, ay, eta, view, u, v):
    s = normalize([ax*view[0], ay*view[1], view[2]])
    z = 1-(1+s[2])*v
    radius = mp.sqrt(1-z*z)
    angle = 2*mp.pi*u
    h = normalize([ax*(radius*mp.cos(angle)+s[0]),
                   ay*(radius*mp.sin(angle)+s[1]), max(mp.mpf(0), z+s[2])])
    c = sum(x*y for x, y in zip(view, h))
    discriminant = 1-eta*eta*(1-c*c)
    if discriminant < 0:
        raise RuntimeError('accepted raw range contains a TIR sample')
    root = mp.sqrt(discriminant)
    fresnel = (((eta*c-root)/(eta*c+root))**2 +
               ((c-eta*root)/(c+eta*root))**2)/2
    reflection = [2*c*x-y for x, y in zip(h, view)]
    transmission = normalize([(eta*c-root)*x-eta*y for x, y in zip(h, view)])
    transmission[2] = -transmission[2]
    rv = mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2)
    def mask(direction):
        x, y, z = direction
        if z <= 0:
            return mp.mpf(0)
        rl = mp.sqrt((ax*x)**2+(ay*y)**2+z*z)
        return z*(view[2]+rv)/(view[2]*rl+z*rv)
    return fresnel*mask(reflection)+(1-fresnel)*mask(transmission)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake')
    parser.add_argument('--lean-dir', type=Path)
    parser.add_argument('--records', type=Path)
    args = parser.parse_args()
    if args.records:
        text = args.records.read_text()
    else:
        if not args.lake or not args.lean_dir:
            parser.error('--lake and --lean-dir are required without --records')
        result = subprocess.run([args.lake, 'env', 'lean', '--run',
                                 'Check/IdealRawHalfResponse.lean'], cwd=args.lean_dir,
                                capture_output=True, text=True, check=False)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        text = result.stdout
    mp.mp.dps = 100
    cells = checks = 0
    for line in text.splitlines():
        if not line.startswith('P '):
            print(line, flush=True)
            continue
        z = list(map(int, line.split()[1:]))
        if len(z) != 26:
            raise RuntimeError('malformed raw-response range record')
        ax, ay, eta = map(value, z[:3])
        view = list(map(value, z[3:6]))
        q = [mp.mpf(z[i])/z[i+1] for i in range(6, 26, 2)]
        a, b, c, d, rawlo, rawhi, lo, hi, baselo, basehi = q
        if not baselo <= lo <= hi <= basehi:
            raise RuntimeError('pointwise range widened previous bound')
        for du, dv in [(0, 0), (1, 1), (mp.mpf(1)/2, mp.mpf(1)/2),
                       (mp.mpf(3)/7, mp.mpf(5)/11), (1, 0)]:
            actual = response(ax, ay, eta, view, a+du*(b-a), c+dv*(d-c))
            if not rawlo <= actual <= rawhi or not lo <= actual <= hi:
                raise RuntimeError(f'actual response escaped raw/refined range: {z[:6]}, {actual}')
            checks += 1
        cells += 1
    summary = next((x for x in text.splitlines() if x.startswith('PASS: physical raw range cases=80,')), None)
    if summary is None or f'accepted={cells},' not in summary or not cells:
        raise RuntimeError('missing raw-response cases or final coverage summary')
    print(f'PASS: 100-digit physical raw response cells={cells}, independent normalized-response samples={checks}')


if __name__ == '__main__':
    main()
