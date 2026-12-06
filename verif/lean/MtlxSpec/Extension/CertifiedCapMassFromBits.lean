import Mathlib
import MtlxSpec.Extension.ConcreteMaskRange
import MtlxSpec.Extension.CertifiedCapMassFromWeights
import MtlxSpec.Extension.GoodSetFromFl

/-!
EXT-SUPPORT: EXT-001 — per-point `Fl` facts for the Smith mask and the weight.

`CertifiedCapMassFromWeights.sampling_energy_alpha015_certified_from_fl` takes
per-point `Fl` facts over a measure space.  This module *derives* them from the
`Bits`-level chains, so the only evaluator-side input is `a2`, `v`, `l` and the
Fresnel factor at each point:

* `G2`, via `ConcreteMaskRange.ggxG2FromAlphaView` (`u24`);
* `g1`, via `ConcreteGDerived.ggxG1FlChainDerived` (`u24`);
* the weight `(fr·G2)/g1`, via `GoodSetFromFl.lobe_weight_rel_error`.

The weight is a product *and* a quotient of already-rounded factors, so its
constant is `((1+u)⁴ + u − 1)/(1−u)` (≈ 5u), not `u`: the two remaining
roundings cannot be hidden.  Feeding it to the energy theorem therefore needs
that theorem's weight constant widened from `u24` to the composed value; the
budget has ~1500× slack for it (`5u ≈ 3e-7` against `1.5e-3`), see
`composed_error_le`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 1000000

namespace MtlxSpec.LobeError

open Binary32

/-! ## Ideal and rounded values at a point -/

/-- Ideal `G2` for one `(a2, v, l)` triple. -/
noncomputable def g2Ideal (a2 v l : Bits) : ℝ :=
  ((value (gNum v l) : Rat) : ℝ) /
    ((value (gDen v l (maskLv a2 v) (maskLv a2 l)) : Rat) : ℝ)

/-- Rounded `G2` bits for one `(a2, v, l)` triple. -/
noncomputable def g2Bits (a2 v l : Bits) : Bits :=
  (div (gNum v l) (gDen v l (maskLv a2 v) (maskLv a2 l))).bits

/-- Effective IOR of the timeline. -/
noncomputable def g2Rounded (a2 v l : Bits) : ℝ := ((value (g2Bits a2 v l) : Rat) : ℝ)

/-- Ideal `g1` for one `(a2, v)` pair. -/
noncomputable def g1Ideal (a2 v : Bits) : ℝ :=
  ((value (mul twoBits v).bits : Rat) : ℝ) / ((value (add v (maskLv a2 v)).bits : Rat) : ℝ)

/-- Rounded `g1` bits. -/
noncomputable def g1Bits (a2 v : Bits) : Bits :=
  (div (mul twoBits v).bits (add v (maskLv a2 v)).bits).bits

/-- Rounded `g1` as a real. -/
noncomputable def g1Rounded (a2 v : Bits) : ℝ := ((value (g1Bits a2 v) : Rat) : ℝ)

/-- The composed weight constant: three factors plus the quotient rounding. -/
noncomputable def weightErr : ℝ :=
  ((1 + u24) ^ 4 + u24 - 1) / (1 - u24)

theorem weightErr_nonneg : 0 ≤ weightErr := by
  unfold weightErr
  have h1 : (0:ℝ) < 1 - u24 := by norm_num [u24]
  have h2 : (0:ℝ) ≤ (1 + u24) ^ 4 + u24 - 1 := by
    have hu0 : (0:ℝ) ≤ u24 := by positivity
    have h4 : (1:ℝ) ≤ (1 + u24) ^ 4 := by
      nlinarith [hu0, sq_nonneg u24, sq_nonneg (1 + u24)]
    linarith [h4, hu0]
  positivity

/-- `5u` is inside the `1101/1000000` good-set constant with four orders of
magnitude to spare, so the widened weight constant costs nothing in the budget. -/
theorem composed_error_le : weightErr ≤ 1101 / 1000000 := by
  unfold weightErr
  have hu : u24 = (2:ℝ)⁻¹ ^ 24 := rfl
  rw [hu]
  norm_num

/-! ## Per-point derivation -/

/-- `G2` and `g1` `Fl` facts at one point, from `a2`, `v` and `l` alone. -/
theorem maskFlFacts (a2 v l : Bits)
    (ha2 : exponent a2 < 255) (hv : exponent v < 255) (hl : exponent l < 255)
    (ha2lo : pow2 (-6) ≤ value a2) (ha2hi : value a2 ≤ 1)
    (hvlo : pow2 (-40) ≤ value v) (hvhi : value v ≤ 1)
    (hllo : pow2 (-40) ≤ value l) (hlhi : value l ≤ 1) :
    Fl u24 (g2Ideal a2 v l) (g2Rounded a2 v l) ∧
    Fl u24 (g1Ideal a2 v) (g1Rounded a2 v) := by
  have hg2 := ggxG2FromAlphaView a2 v l ha2 hv hl ha2lo ha2hi hvlo hvhi hllo hlhi
  obtain ⟨_, _, _, hg2Fl, _, _⟩ := hg2
  have hv0 : (0 : Rat) ≤ value v := le_trans (by norm_num [pow2]) hvlo
  have hmv := maskSqrtFeeds a2 v ha2 hv ha2lo ha2hi hv0 hvhi
  have hg1 := ggxG1FlChainDerived v (maskLv a2 v) hv hmv.1 hvlo hvhi
    (le_trans (by norm_num [pow2]) hmv.2.1) hmv.2.1 hmv.2.2
  obtain ⟨_, _, _, _, _, hg1Fl, _, _⟩ := hg1
  exact ⟨hg2Fl, hg1Fl⟩

/-- The weight `(F·G2)/g1` inherits the composed relative error `weightErr`
from the three already-rounded factors (`GoodSetFromFl.lobe_weight_rel_error`).
This is the form the energy theorem needs; its constant is `weightErr ≈ 5u`,
not `u`, because the product and the quotient each round. -/
theorem weightErrBound {F Fh G2 G2h g1 g1h W : ℝ}
    (hF : Fl u24 F Fh) (hG2 : Fl u24 G2 G2h) (hg1 : Fl u24 g1 g1h)
    (hg1nz : g1 ≠ 0) (hW : Fl u24 (Fh * G2h / g1h) W) :
    |W - F * G2 / g1| ≤ weightErr * |F * G2 / g1| := by
  have h := lobe_weight_rel_error (u := u24) (by positivity) (by norm_num [u24])
    hF hG2 hg1 hg1nz hW
  unfold weightErr
  linarith [h]

end MtlxSpec.LobeError
