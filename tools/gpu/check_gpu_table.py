#!/usr/bin/env python3
"""Validate a GPU certified-albedo table (tools/gpu/certify_albedo_gpu.hip --json).

1. Consistency with the CPU certificate (scripts/certify-albedo.py JSON): both enclose the
   same exact value, so the intervals must overlap in every common cell.
2. Containment: at random points inside random cells, the independent float quadrature
   ref_albedo() of scripts/certify-albedo.py (spherical microfacet coordinates; shares no
   code with either certified integrand) must lie inside the GPU interval, up to its own
   quadrature error (reported, n=512).
Exit status 1 on any violation.
"""
import argparse, importlib.util, json, math, os, random, sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('cert', os.path.join(here, '..', '..', 'scripts', 'certify-albedo.py'))
cert = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cert)


def load(path):
    d = json.load(open(path))
    cells = {}
    for c in d['cells']:
        if 'hi' not in c:
            continue
        cells[(c['eta'], c['alpha'], c['mu'])] = (float.fromhex(c['lo']), float.fromhex(c['hi']))
    return d, cells


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('gpu_json')
    ap.add_argument('--cpu-json', help='CPU certificate to cross-check')
    ap.add_argument('--samples', type=int, default=60)
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    d, g = load(a.gpu_json)
    MU, AL, etas, hw = d['mu_cells'], d['alpha_cells'], d['eta'], d['eta_halfwidth']
    bad = 0
    if a.cpu_json:
        dc, c = load(a.cpu_json)
        cpu_eta = dc['eta']
        n = tighter = 0
        gain = []
        for (e, j, i), (glo, ghi) in g.items():
            # map eta index through the eta value
            try:
                ec = cpu_eta.index(etas[e])
            except ValueError:
                continue
            if (ec, j, i) not in c:
                continue
            clo, chi = c[(ec, j, i)]
            n += 1
            if glo > chi or clo > ghi:
                bad += 1
                print(f'DISJOINT cell eta={etas[e]} a={j} mu={i}: gpu [{glo},{ghi}] cpu [{clo},{chi}]')
            if ghi < chi:
                tighter += 1
            gain.append(chi - ghi)
        gain.sort()
        print(f'cpu cross-check: {n} common cells, {bad} disjoint, GPU upper tighter in {tighter}; '
              f'median upper improvement {gain[len(gain)//2]:.4f}' if gain else 'no common cells')
    rng = random.Random(a.seed)
    keys = list(g.keys())
    worst = 0.0
    for _ in range(a.samples):
        e, j, i = rng.choice(keys)
        lo, hi = g[(e, j, i)]
        mu = max(i / MU, 1 / 64) + rng.random() * ((i + 1) / MU - max(i / MU, 1 / 64))
        al = max(j / AL, 1 / 64) + rng.random() * ((j + 1) / AL - max(j / AL, 1 / 64))
        eta = etas[e] - hw + rng.random() * 2 * hw
        r = cert.ref_albedo(mu, al, eta, 512)
        r2 = cert.ref_albedo(mu, al, eta, 256)
        q = abs(r - r2)
        ok = lo - q <= r <= hi + q
        bad += not ok
        worst = max(worst, hi - r)
        if not ok:
            print(f'NOT CONTAINED cell ({e},{j},{i}) mu={mu:.4f} a={al:.4f} eta={eta:.4f}: '
                  f'ref {r:.6f} (quad {q:.1e}) not in [{lo:.6f},{hi:.6f}]')
    print(f'containment: {a.samples} random points, {"all contained" if not bad else "VIOLATIONS"}; '
          f'max (upper - value) {worst:.4f}')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
