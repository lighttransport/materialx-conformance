#!/usr/bin/env python3
"""Check an LRT_SPECTRAL_SWEEP log, including every exact RGB inequality in Lean."""

import math
from fractions import Fraction
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = ("grey-d65", "orange-d65", "spec-d65", "coat-d65", "metal-d65",
         "grey-A", "grey-d50", "thin-d65", "fluor-d65")


def check(log):
    expected = {(name, 7+k+101*j, 1+101*j)
                for k, name in enumerate(CASES) for j in range(4)}
    errors = []
    proofs = ["set_option maxRecDepth 4096"]
    for line in log.splitlines():
        if not line.startswith("pair "):
            continue
        _, name, cpu, gpu, *words = line.split()
        key = name, int(cpu), int(gpu)
        if key not in expected or len(words) != 6:
            raise ValueError(f"unexpected or duplicate pair {key}")
        expected.remove(key)
        # A common power of two cancels in the squared relative error.
        values = [float.fromhex(w) for w in words]
        if any(not math.isfinite(v) or struct.unpack("f", struct.pack("f", v))[0] != v
               for v in values):
            raise ValueError(f"invalid binary32 disc mean for {key}")
        rgb = [Fraction(v) for v in values]
        scale = max(x.denominator for x in rgb)
        a, b, c, x, y, z = [int(q*scale) for q in rgb]
        ref = a*a+b*b+c*c
        diff = (x-a)**2+(y-b)**2+(z-c)**2
        if not ref or 10000*diff >= 9*ref:
            raise ValueError(f"disc mean outside 3% for {key}")
        errors.append(Fraction(diff, ref))
        proofs.append(f"""example :
    let sq := fun t : Int => t*t
    10000*(sq ({x} - ({a})) + sq ({y} - ({b})) + sq ({z} - ({c}))) <
      9*(sq ({a}) + sq ({b}) + sq ({c})) := by decide +kernel""")
    if expected or "0 failures" not in log.splitlines():
        raise ValueError(f"incomplete or failed renderer sweep, missing {sorted(expected)}")
    return proofs, errors


def main(path):
    proofs, errors = check(Path(path).read_text())
    with tempfile.TemporaryDirectory() as directory:
        proof = Path(directory) / "SpectralPairs.lean"
        proof.write_text("\n".join(proofs)+"\n")
        subprocess.run(["bash", "-ec", '''
source ../../scripts/lean-resources.sh
"${LEAN_RUN[@]}" timeout 3500 lake env lean "$1"
''', "spectral-pairs", proof], cwd=ROOT/"verif/lean", check=True)
    print(f"{len(errors)} pairs checked, peak {math.sqrt(max(errors)):.8g}, "
          f"RMS {math.sqrt(sum(errors)/len(errors)):.8g}")


if __name__ == "__main__":
    main(sys.argv[1])
