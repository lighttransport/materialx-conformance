#!/usr/bin/env python3
"""Convert a rational albedo cell certificate to the dyadic form (MtlxSpec.AlbedoDyadicWitness).

Untrusted source rewriting only: the Lean kernel re-checks the converted certificate, and
`checkDyadic*Certificate_eq` proves that the dyadic check equals the rational check of the
converted witness.

* Witness bounds `((n : Rat) / 2^k)` become integer numerators over `2^61`, written as raw
  literals (`Int.ofNat (nat_lit m)`), so elaboration runs no typeclass search per number.
  A bound finer than `2^-61` (only the `-k·2^-149` lower sentinels) keeps its numerator
  `-k`, which widens it outward by `2^88` and keeps sums of sentinels exact. The kernel
  re-checks the widened witness.
* The remaining rationals (azimuth boxes, split coordinates) become `mkRat` of raw literals.
* The proof tail is retargeted to the dyadic checker.

* In a sharded chunk module (`AlbedoCertificateData/*/ChunkNNN.lean`) each per-leaf theorem
  is retargeted to `dyadicNumericalAlbedoLeaf` and wrapped by `ValidatedAlbedoLeaf.ofDyadic`,
  so the cell module and its cached certificate stay unchanged.

Usage: dyadic-albedo-certificate.py IN.lean OUT.lean
"""
import re
import sys

SCALE = 61
RAT = re.compile(r'\(\((-?\d+) : Rat\) / (\d+)\)')
PAIR = re.compile(r'⟨' + RAT.pattern + ',' + RAT.pattern + '⟩')


def int_lit(n: int) -> str:
    if n >= 0:
        return f'(Int.ofNat (nat_lit {n}))'
    return f'(Int.negSucc (nat_lit {-n - 1}))'


def dyadic(num: int, den: int, upper: bool) -> str:
    if den <= 0 or den & (den - 1):
        raise ValueError(f'not a dyadic bound: {num}/{den}')
    scaled = num << SCALE
    if scaled % den == 0:
        return int_lit(scaled // den)
    # Finer than 2^-SCALE: only the tiny sentinels near zero. Keep their numerator over 2^149,
    # i.e. scale them up by 2^(149-SCALE) away from zero, which widens the bound outward
    # (lower bounds are negative, upper bounds positive) and keeps sums of sentinels exact.
    fine = (num << 149) // den
    if (num << 149) % den or abs(fine) >= 1 << 16 or (fine > 0) != upper:
        raise ValueError(f'bound finer than 2^-{SCALE} that is not a sentinel: {num}/{den}')
    return int_lit(fine)


def dyadic_pair(m: re.Match) -> str:
    lo = dyadic(int(m.group(1)), int(m.group(2)), False)
    hi = dyadic(int(m.group(3)), int(m.group(4)), True)
    return f'⟨{lo},{hi}⟩'


def raw_rat(m: re.Match) -> str:
    num, den = int(m.group(1)), int(m.group(2))
    return f'(mkRat {int_lit(num)} (nat_lit {den}))'


def convert(src: str) -> str:
    out = []
    in_witness = False
    for line in src.splitlines(keepends=True):
        if ': RationalExpressionWitness := [' in line:
            in_witness = True
            line = line.replace('RationalExpressionWitness', 'DyadicExpressionWitness')
        elif in_witness and line.startswith(']'):
            in_witness = False
        elif in_witness:
            line = PAIR.sub(dyadic_pair, line)
            if RAT.search(line):
                raise ValueError(f'unpaired witness bound: {line.strip()}')
        else:
            line = line.replace('RationalAlbedoRangeWitness', 'DyadicAlbedoRangeWitness')
            line = line.replace(': RationalAlbedoCertificate :=', ': DyadicAlbedoCertificate :=')
            if not line.startswith('noncomputable def tableUpper'):
                line = RAT.sub(raw_rat, line)
        out.append(line)
    text = ''.join(out)
    text = text.replace('import MtlxSpec.AlbedoCellOracle\n',
                        'import MtlxSpec.AlbedoCellOracle\nimport MtlxSpec.AlbedoDyadicWitness\n', 1)
    if 'import MtlxSpec.AlbedoDyadicWitness' not in text:
        text = 'import MtlxSpec.AlbedoDyadicWitness\n' + text
    for kind, dy in (('checkRationalAlbedoCertificate', 'checkDyadicAlbedoCertificate'),
                     ('checkIsotropicAlbedoCertificate', 'checkDyadicIsotropicAlbedoCertificate')):
        text = text.replace(
            f'apply {kind}_visible_sound params certificate tableUpper certificate_accepted',
            f'apply {kind}_visible_sound params certificate.toQ tableUpper '
            f'(({dy}_eq _ _ _).trans certificate_accepted)')
        text = text.replace(f'theorem certificate_accepted : {kind} params',
                            f'theorem certificate_accepted : {dy} params')
    # Sharded chunk modules: each leaf is its own kernel check, cached as a ValidatedAlbedoLeaf.
    text = text.replace(' : numericalAlbedoLeaf params ', ' : dyadicNumericalAlbedoLeaf params ')
    text = re.sub(r'(: ValidatedAlbedoLeaf params \w+ := )⟨(leaf\d+),(.*),(leaf\d+Bounds),(leaf\d+_accepted)⟩',
                  r'\1.ofDyadic \2 \3 \4 \5', text)
    text = re.sub(r'(\.ofDyadic leaf\d+ )(.*?)( leaf\d+Bounds)',
                  lambda m: m.group(1) + m.group(2).replace('),(', ') (') + m.group(3), text)
    text = text.replace('installedVisibleAlbedoCell_of_isotropic_certificate',
                        'installedVisibleAlbedoCell_of_dyadic_isotropic_certificate')
    text = text.replace('installedVisibleAlbedoCell_of_certificate',
                        'installedVisibleAlbedoCell_of_dyadic_certificate')
    return text


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    with open(sys.argv[1]) as f:
        src = f.read()
    with open(sys.argv[2], 'w') as f:
        f.write(convert(src))


if __name__ == '__main__':
    main()
