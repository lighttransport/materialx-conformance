import Mathlib
import MtlxSpec.LobeErrorCalculus
import MtlxSpec.Extension.SmithMaskEnergy

/-!
EXT-SUPPORT: EXT-001 — good-set error from per-step `Fl` facts.

`Extension/CertifiedCapMass.sampling_energy_alpha015_certified` carries the
premise

    hgood : ∀ x ∈ G, |fh x - f x| ≤ 1101 / 1000000

which the earlier factorwise chain could only justify numerically.  With the
assembly chains (`ConcreteGChain.lobeWeightFlChain`, `ConcreteDChain`) the
relative error of the lobe weight is three `Fl u24` facts composed through a
product and a quotient, at most `((1+u)^4 + u - 1)/(1-u)`.  For `u = 2⁻²⁴` that
is about `5u ≈ 3e-7`, four orders of magnitude inside `1101/1000000`.

This module states the composition and the numeric corollary, so `hgood`
follows from per-direction `Fl` facts plus `|f| ≤ 1` — the latter being the
pointwise weight bound of `SmithMaskEnergy`.  It does **not** instantiate the
per-direction `Fl` facts over the good set; that is the derived-range companion.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

/-- Composing `Fl` through `(F·G2)/g1`: a rounded product of two rounded factors
(three `Fl` facts), then the rounded quotient. -/
theorem lobe_weight_rel_error {u F Fh G2 G2h g1 g1h W : ℝ}
    (hu : 0 ≤ u) (hu1 : u < 1)
    (hF : Fl u F Fh) (hG2 : Fl u G2 G2h) (hg1 : Fl u g1 g1h)
    (hg1nz : g1 ≠ 0) (hW : Fl u (Fh * G2h / g1h) W) :
    |W - F * G2 / g1| ≤ ((1 + u) ^ 4 + u - 1) / (1 - u) * |F * G2 / g1| := by
  have hFu : Rel F Fh u := hF.abs_sub
  have hG2u : Rel G2 G2h u := hG2.abs_sub
  have hprod : Rel (F * G2) (Fh * G2h) ((1 + u) * (1 + u) * (1 + u) - 1) :=
    rel_mul hu hu hu hFu hG2u ⟨0, by simpa using hu, by ring⟩
  have ha0 : 0 ≤ (1 + u) * (1 + u) * (1 + u) - 1 := by nlinarith [hu]
  have hq := rel_div hu ha0 hu hu1 hg1nz hprod hg1.abs_sub hW
  have hc : ((1 + ((1 + u) * (1 + u) * (1 + u) - 1)) * (1 + u) + u - 1) / (1 - u) + 0
      = ((1 + u) ^ 4 + u - 1) / (1 - u) := by ring
  rw [hc] at hq
  unfold Rel at hq
  exact hq

/-- At `u = 2⁻²⁴` the composed relative error is inside the `1101/1000000`
good-set constant with four orders of magnitude to spare. -/
theorem lobe_weight_rel_error_24 {F Fh G2 G2h g1 g1h W : ℝ}
    (hF : Fl ((2 : ℝ)⁻¹ ^ 24) F Fh) (hG2 : Fl ((2 : ℝ)⁻¹ ^ 24) G2 G2h)
    (hg1 : Fl ((2 : ℝ)⁻¹ ^ 24) g1 g1h)
    (hg1nz : g1 ≠ 0) (hW : Fl ((2 : ℝ)⁻¹ ^ 24) (Fh * G2h / g1h) W) :
    |W - F * G2 / g1| ≤ (1101 / 1000000) * |F * G2 / g1| := by
  have h := lobe_weight_rel_error (u := (2 : ℝ)⁻¹ ^ 24) (by positivity) (by norm_num)
    hF hG2 hg1 hg1nz hW
  have hc : ((1 + (2 : ℝ)⁻¹ ^ 24) ^ 4 + (2 : ℝ)⁻¹ ^ 24 - 1) / (1 - (2 : ℝ)⁻¹ ^ 24)
      ≤ 1101 / 1000000 := by norm_num
  have h0 : (0 : ℝ) ≤ |F * G2 / g1| := abs_nonneg _
  nlinarith [h, hc, h0]

/-- `hgood`'s absolute shape follows from the relative bound once the ideal lobe
weight is at most one, which `SmithMaskEnergy.lobe_weight_sum_le_one` supplies. -/
theorem goodSet_error_abs {f fh : ℝ}
    (h : |fh - f| ≤ (1101 / 1000000) * |f|) (hf : |f| ≤ 1) :
    |fh - f| ≤ 1101 / 1000000 := by
  nlinarith [abs_nonneg f]

end MtlxSpec.LobeError
