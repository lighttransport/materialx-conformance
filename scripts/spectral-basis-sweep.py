#!/usr/bin/env python3
"""Reconstruction error of compact spectrum bases on the 24 ColorChecker Classic 2018 patches.

Pure Python (no numpy). Colour pipeline: CIE 1931 2 degree observer and CIE D65, perfect reflector = white, CIEDE2000.
usage: spectral-basis-sweep.py reflectance.csv [cmf.cmf illuminant.sp]
reflectance.csv: EstimatedReflectanceColorcheckerClassic2018_20201027.csv (380-780 nm, 1 nm).
cmf/illuminant: ArgyllCMS .cmf/.sp files at 5 nm (e.g. colord's CIE1931-2deg-XYZ.cmf and
CIE-D65.sp), interpolated linearly to 1 nm. Without them the script falls back to the
Wyman-Sloan-Shirley 2013 analytic CIE fit and a 6504 K blackbody, which is only approximate.
"""
import csv, math, sys

def g(l, mu, s1, s2):
    t = (l - mu) / (s1 if l < mu else s2)
    return math.exp(-0.5 * t * t)

def cmf(l):
    return (1.056*g(l,599.8,37.9,31.0) + 0.362*g(l,442.0,16.0,26.7) - 0.065*g(l,501.1,20.4,26.2),
            0.821*g(l,568.8,46.9,40.5) + 0.286*g(l,530.9,16.3,31.1),
            1.217*g(l,437.0,11.8,36.0) + 0.681*g(l,459.0,26.0,13.8))

def planck(l_nm, T=6504.0):
    l = l_nm * 1e-9
    return 1.0 / (l**5 * (math.exp(1.4388e-2 / (l * T)) - 1.0))

WL = [380.0 + i for i in range(401)]
CM = [cmf(l) for l in WL]
IL = [planck(l) for l in WL]

def read_sp(path):
    """ArgyllCMS spectral file -> list of (start_nm, step_nm, [row...])."""
    t = open(path).read().split("\n")
    start = float(next(l for l in t if l.startswith("SPECTRAL_START_NM")).split()[1])
    end = float(next(l for l in t if l.startswith("SPECTRAL_END_NM")).split()[1])
    bands = int(next(l for l in t if l.startswith("SPECTRAL_BANDS")).split()[1])
    d = t.index("BEGIN_DATA") + 1
    rows = [[float(v) for v in l.split()] for l in t[d:t.index("END_DATA")] if l.strip()]
    return start, (end - start) / (bands - 1), rows

def resample(start, step, row):
    out = []
    for l in WL:
        u = (l - start) / step; j = int(math.floor(u)); f = u - j
        out.append(row[j] + f * (row[j + 1] - row[j]) if 0 <= j < len(row) - 1 else row[min(max(j, 0), len(row) - 1)])
    return out

def use_tables(cmf_path, ill_path):
    global CM, IL
    s0, st, rows = read_sp(cmf_path)
    ch = [resample(s0, st, r) for r in rows]
    CM = [tuple(ch[c][i] for c in range(3)) for i in range(401)]
    s0, st, rows = read_sp(ill_path)
    IL = resample(s0, st, rows[0])
    finish()

def finish():
    global K, WHITE
    K = 1.0 / sum(IL[i] * CM[i][1] for i in range(401))
    WHITE = tuple(K * sum(IL[i] * CM[i][c] for i in range(401)) for c in range(3))

finish()

def xyz(refl):
    return tuple(K * sum(IL[i] * CM[i][c] * refl[i] for i in range(401)) for c in range(3))

def lab(x):
    f = lambda t: t ** (1/3) if t > 216/24389 else (24389/27 * t + 16) / 116
    fx, fy, fz = (f(x[c] / WHITE[c]) for c in range(3))
    return 116*fy - 16, 500*(fx - fy), 200*(fy - fz)

def de2000(a, b):
    L1, a1, b1 = a; L2, a2, b2 = b
    C1, C2 = math.hypot(a1, b1), math.hypot(a2, b2)
    Cm = (C1 + C2) / 2
    G = 0.5 * (1 - math.sqrt(Cm**7 / (Cm**7 + 25**7)))
    a1p, a2p = (1+G)*a1, (1+G)*a2
    C1p, C2p = math.hypot(a1p, b1), math.hypot(a2p, b2)
    h = lambda y, x: (math.degrees(math.atan2(y, x)) % 360) if (x or y) else 0.0
    h1, h2 = h(b1, a1p), h(b2, a2p)
    dL, dC = L2 - L1, C2p - C1p
    if C1p * C2p == 0: dh = 0.0
    else:
        dh = h2 - h1
        dh -= 360 if dh > 180 else (-360 if dh < -180 else 0)
    dH = 2 * math.sqrt(C1p * C2p) * math.sin(math.radians(dh / 2))
    Lm, Cpm = (L1 + L2) / 2, (C1p + C2p) / 2
    if C1p * C2p == 0: hm = h1 + h2
    elif abs(h1 - h2) <= 180: hm = (h1 + h2) / 2
    else: hm = (h1 + h2 + (360 if h1 + h2 < 360 else -360)) / 2
    T = (1 - 0.17*math.cos(math.radians(hm-30)) + 0.24*math.cos(math.radians(2*hm))
         + 0.32*math.cos(math.radians(3*hm+6)) - 0.20*math.cos(math.radians(4*hm-63)))
    SL = 1 + 0.015*(Lm-50)**2 / math.sqrt(20 + (Lm-50)**2)
    SC, SH = 1 + 0.045*Cpm, 1 + 0.015*Cpm*T
    RT = (-2*math.sqrt(Cpm**7/(Cpm**7+25**7))
          * math.sin(math.radians(60*math.exp(-(((hm-275)/25)**2)))))
    return math.sqrt((dL/SL)**2 + (dC/SC)**2 + (dH/SH)**2 + RT*(dC/SC)*(dH/SH))

def solve(A, b):
    n = len(b); M = [A[i][:] + [b[i]] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(M[r][i])); M[i], M[p] = M[p], M[i]
        for r in range(n):
            if r != i:
                f = M[r][i] / M[i][i]
                M[r] = [M[r][c] - f * M[i][c] for c in range(n + 1)]
    return [M[i][n] / M[i][i] for i in range(n)]

def cosine_fit(refl, n):
    """Least-squares coefficients of cos(k*pi*t), k<n, t in [0,1]; clamped to [0,1] on decode."""
    B = [[math.cos(k * math.pi * i / 400) for i in range(401)] for k in range(n)]
    A = [[sum(B[j][i] * B[k][i] for i in range(401)) for k in range(n)] for j in range(n)]
    c = solve(A, [sum(B[j][i] * refl[i] for i in range(401)) for j in range(n)])
    return [min(1.0, max(0.0, sum(c[k] * B[k][i] for k in range(n)))) for i in range(401)]

def band_interp(refl, n):
    """Samples at n uniform wavelengths (ends included), linear interpolation."""
    out = []
    for i in range(401):
        u = i / 400 * (n - 1); j = min(int(u), n - 2); f = u - j
        a, b = refl[round(j * 400 / (n - 1))], refl[round((j + 1) * 400 / (n - 1))]
        out.append(a + f * (b - a))
    return out

def product_error(cols, n=8):
    """dE00 of (decode a)*(decode b) re-encoded to n cosine terms, against the exact product of the
    measured spectra, over all 24 x 24 patch pairs. This is what a layered tint costs."""
    e = []
    for a in cols:
        fa = cosine_fit(a, n)
        for b in cols:
            ref = [x * y for x, y in zip(a, b)]
            got = cosine_fit([x * y for x, y in zip(fa, cosine_fit(b, n))], n)
            e.append(de2000(lab(xyz(ref)), lab(xyz(got))))
    e.sort()
    return sum(e) / len(e), e[int(0.99 * len(e))], e[-1]

def main():
    if len(sys.argv) not in (2, 4):
        sys.exit(__doc__)
    path = sys.argv[1]
    if len(sys.argv) == 4:
        use_tables(sys.argv[2], sys.argv[3])
    rows = list(csv.reader(open(path)))
    names = rows[0][2:]
    cols = [[float(r[c]) for r in rows[1:]] for c in range(2, 26)]
    print(f"{'basis':14s} {'mean':>6s} {'max':>6s}  worst patch")
    for label, fn, ns in (("cosine", cosine_fit, (4, 6, 8, 10, 12)), ("bands", band_interp, (6, 8, 12))):
        for n in ns:
            e = [de2000(lab(xyz(r)), lab(xyz(fn(r, n)))) for r in cols]
            w = max(range(24), key=lambda i: e[i])
            print(f"{label+'-'+str(n):14s} {sum(e)/24:6.2f} {max(e):6.2f}  {names[w]}")
    m, p99, mx = product_error(cols)
    print(f"cosine-8 product of two patches (576 pairs): mean {m:.2f}  p99 {p99:.2f}  max {mx:.2f}")
main()
