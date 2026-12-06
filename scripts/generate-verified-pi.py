#!/usr/bin/env python3
"""Regenerate untrusted rational witnesses for the kernel-checked pi certificate.

The Machin approximation proposes coefficient bits; exact Archimedean rational
inequalities supply Lean witnesses. The compiled Lean proofs, not this script,
establish their validity.
"""
import argparse
from fractions import Fraction
from math import isqrt
from pathlib import Path

TEMPLATE = 'import Mathlib.Analysis.Real.Pi.Bounds\nimport Mathlib.Tactic\n\n/-!\n# Kernel-checked pi enclosures for binary32 full-range reduction\nGenerated rational witnesses; `pi_lower_bound`/`pi_upper_bound` construct ordinary\nproof terms, without native_decide or project axioms. Witness generation is not trusted.\n-/\nnamespace MtlxSpec.VerifiedTrig\nset_option exponentiation.threshold 2048\nopen Real\nset_option maxRecDepth 20000 in\nset_option maxHeartbeats 4000000 in\ntheorem pi272_lower : (@PI_LO@ : ℝ)/2^272 < π := by\n  pi_lower_bound [\n@LOWER@]\n\nset_option maxRecDepth 20000 in\nset_option maxHeartbeats 4000000 in\ntheorem pi272_upper : π < (@PI_HI@ : ℝ)/2^272 := by\n  pi_upper_bound [\n@UPPER@]\n\n/-- Lower fixed-point 2/pi coefficient (256 fractional bits). -/\ndef twoOverPi256 : Nat := @TWO_OVER_PI@\n/-- Lower fixed-point pi/2 coefficient (256 fractional bits). -/\ndef halfPi256 : Nat := @HALF_PI@\n\ntheorem twoOverPi256_bounds :\n    (twoOverPi256 : ℝ)/2^256 ≤ 2/π ∧ 2/π ≤ ((twoOverPi256+1 : Nat) : ℝ)/2^256 := by\n  have hl := pi272_lower\n  have hu := pi272_upper\n  constructor\n  · rw [le_div_iff₀ pi_pos]\n    have hk : 0 ≤ (twoOverPi256 : ℝ)/2^256 := by positivity\n    have hm := mul_le_mul_of_nonneg_left hu.le hk\n    norm_num [twoOverPi256] at hm ⊢\n    linarith\n  · rw [div_le_iff₀ pi_pos]\n    have hk : 0 ≤ ((twoOverPi256+1 : Nat) : ℝ)/2^256 := by positivity\n    have hm := mul_le_mul_of_nonneg_left hl.le hk\n    norm_num [twoOverPi256] at hm ⊢\n    linarith\n\ntheorem halfPi256_bounds :\n    (halfPi256 : ℝ)/2^256 ≤ π/2 ∧ π/2 ≤ ((halfPi256+1 : Nat) : ℝ)/2^256 := by\n  have hl := pi272_lower\n  have hu := pi272_upper\n  constructor\n  · calc (halfPi256 : ℝ)/2^256 ≤\n          (@PI_LO@ : ℝ)/2^272/2 := by norm_num [halfPi256]\n         _ ≤ π/2 := div_le_div_of_nonneg_right hl.le (by norm_num)\n  · calc π/2 ≤\n          (@PI_HI@ : ℝ)/2^272/2 :=\n            div_le_div_of_nonneg_right hu.le (by norm_num)\n         _ ≤ ((halfPi256+1 : Nat) : ℝ)/2^256 := by norm_num [halfPi256]\n\nend MtlxSpec.VerifiedTrig\n'


def atan_approx(n):
    return sum((Fraction((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(160)),Fraction(0))


def generate():
    pi=16*atan_approx(5)-4*atan_approx(239)
    scaled=pi*2**272
    p=scaled.numerator//scaled.denominator
    denominator=2**640
    lo=up=0
    lower=[]
    upper=[]
    for _ in range(140):
        square=(2*denominator+lo)*denominator
        lo=isqrt(square)
        upper.append(lo)
        square=(2*denominator+up)*denominator
        root=isqrt(square)
        up=root+(root*root<square)
        lower.append(up)
    assert Fraction(up,denominator)<=2-(Fraction(p,2**272)/2**141)**2
    assert Fraction(lo,denominator)>=2-((Fraction(p+1,2**272)-Fraction(1,4**140))/2**141)**2
    text=TEMPLATE
    values={'LOWER':',\n'.join(f'    {x}/(2^640)' for x in lower),
            'UPPER':',\n'.join(f'    {x}/(2^640)' for x in upper),
            'PI_LO':str(p),'PI_HI':str(p+1),
            'TWO_OVER_PI':str((2/pi*2**256).__floor__()),
            'HALF_PI':str((pi/2*2**256).__floor__())}
    for key,value in values.items():
        text=text.replace('@'+key+'@',value)
    return text


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    target=Path(__file__).resolve().parents[1]/'verif/lean/MtlxSpec/VerifiedPi.lean'
    text=generate()
    if args.check:
        if target.read_text()!=text:
            raise SystemExit('verified pi certificate drift')
        print('verified pi certificate: no drift')
    else:
        target.write_text(text)

if __name__=='__main__':
    main()
