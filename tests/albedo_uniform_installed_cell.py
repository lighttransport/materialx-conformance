#!/usr/bin/env python3
"""Replay one full installed-cell ideal-integral bound through the proved checker.

This checks the older executable acceptance path. The root-imported
AlbedoCertificates.Cell1_32_32 separately kernel-checks a pruned rational
certificate and its physical VNDF integral/domain binding.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import re
import struct
import subprocess
from albedo_uniform_geometry import response


def f32_fraction(text):
    return Fraction(struct.unpack("<f", struct.pack("<f", float(text)))[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-checker", required=True)
    parser.add_argument("--header", required=True)
    args = parser.parse_args()
    header = Path(args.header).read_text()
    assert int(re.search(r"#define CERT_ALBEDO_MU (\d+)", header)[1]) == 64
    assert int(re.search(r"#define CERT_ALBEDO_ALPHA (\d+)", header)[1]) == 64
    centres = re.search(r"cert_albedo_eta\[CERT_ALBEDO_ETA_COUNT\] = \{([^}]*)\}", header)[1].split(",")
    centre = Fraction(float(centres[1]))
    halfwidth = Fraction(float(re.search(r"#define CERT_ALBEDO_ETA_HALFWIDTH ([0-9.eE+-]+)", header)[1]))
    assert centre == Fraction(3, 2)
    bits = [1056964608, 1057226752, 1056964608, 1057226752, 1069463633, 1069631407]
    endpoints = [Fraction(struct.unpack("<f", struct.pack("<I", b))[0]) for b in bits]
    assert endpoints[:4] == [Fraction(32, 64), Fraction(33, 64)]*2
    assert endpoints[4] <= centre-halfwidth and centre+halfwidth <= endpoints[5]
    table = header[header.index("cert_albedo_upper_tab"):]
    literals = re.findall(r"([0-9]+\.[0-9]+(?:e[+-][0-9]+)?)f", table)
    assert len(literals) == 4*64*64
    upper = f32_fraction(literals[64*64+32*64+32])
    assert upper < 1, "fixture must exercise a useful installed entry"
    topology = Path(__file__).resolve().parents[1]/"verif/lean/certificates/albedo/eta1-alpha32-mu32.uvp"
    result = subprocess.run([args.lean_checker, str(topology), *map(str, bits),
                             str(upper.numerator), str(upper.denominator)],
                            text=True, capture_output=True, timeout=480)
    assert result.returncode == 0, result.stdout+result.stderr
    assert "uniform ideal cap integral accepted" in result.stdout, result.stdout
    print(result.stdout, end="")
    # Independent scalar midpoint quadrature covers the entire UV domain,
    # including reflection rejection and TIR, at every material-box corner.
    # This is regression evidence, not the formal enclosure argument.
    values = []
    n = 64
    for mu in endpoints[:2]:
        for alpha in endpoints[2:4]:
            for eta in endpoints[4:]:
                value = sum(response(float(mu), float(alpha), float(eta),
                                     (i+.5)/n, (j+.5)/n)
                            for i in range(n) for j in range(n))/(n*n)
                assert 0 <= value <= float(upper), (mu, alpha, eta, value, upper)
                values.append(value)
    print(f"independent whole-UV corner quadrature: [{min(values):.9f}, {max(values):.9f}]")
    print("full installed parameter domain replayed; root rational certificate supplies the separate kernel proof")


if __name__ == "__main__":
    main()
