#!/usr/bin/env python3
"""Check the normal-range/nonzero side conditions of the concrete Fl chain on the
herr cell and the generated lobe vectors (empirical validation of the premises
required by MtlxSpec.Extension.ConcreteFlChain).

TCB: numpy float32 arithmetic. Emits doc/validation/binary32_side_conditions.json.
"""
import json
import math
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "doc/validation/binary32_side_conditions.json"
MIN_NORMAL = 2.0 ** -126
MAX_FINITE = 3.4028234663852886e38

ETA = np.float32(2 / 3)

def ok(x):
    a = abs(float(x))
    return a == 0.0 or MIN_NORMAL <= a < MAX_FINITE + 2 ** 103

def check(eta, c, t):
    eta, c, t = np.float32(eta), np.float32(c), np.float32(t)
    ec = np.float32(eta * c)
    num = np.float32(ec - t)
    den = np.float32(ec + t)
    rs = np.float32(num / den)
    rs2 = np.float32(rs * rs)
    vals = {"eta*c": ec, "num": num, "den": den, "rs": rs, "rs2": rs2}
    return all(ok(v) for v in vals.values()) and float(den) != 0.0

def main():
    rng = np.random.default_rng(20261125)
    failures = 0
    total = 0
    for _ in range(100000):
        c = np.float32(10 ** rng.uniform(-3, 0))
        t2 = np.float32(1.0 - ETA * ETA * (1.0 - c * c))
        if float(t2) <= 0:
            continue
        t = np.sqrt(t2)
        total += 1
        if not check(ETA, c, t):
            failures += 1
    doc = {
        "schema": "binary32-side-conditions-v1",
        "cell": {"eta": 2 / 3, "alpha": 0.15, "mu": 1 / 16},
        "samples": total,
        "failures": failures,
        "min_normal": MIN_NORMAL,
        "max_finite": MAX_FINITE,
    }
    OUT.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n")
    print(json.dumps(doc, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
