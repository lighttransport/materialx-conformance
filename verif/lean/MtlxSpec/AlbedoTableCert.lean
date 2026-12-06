import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-!
SPEC: OpenPBR energy conservation of the dielectric interface; LightRT
`--energy-mode conservative` (doc/validation/certified-albedo.md).

Soundness of the shared reflection/transmission scale used by conservative mode.

* This generic scale layer takes `R + T ≤ up ≤ 1` as explicit hypotheses.
  `AlbedoRationalWitness` provides a kernel-checked integral-certificate route
  to such bounds; `AlbedoCertificates.Cell1_32_32` instantiates one installed
  cell. The complete installed-table oracle remains open; executable Python
  certifier output alone does not discharge these hypotheses.
* The native scale is `s = 1 / min 1 (up + δ)`. Both lobes are multiplied by `s`, so
  the scaled interface albedo is `s R + s T`.
* `cell_lookup_sound`: the maximum over all covering cells is still an upper bound
  when the exact input lies in at least one of them.
* `scaled_rounded_le_one`: one relative rounding of the scaled result by at most `u`
  (binary32: `u = 2⁻²⁴`) keeps it at most one provided `u * up ≤ δ` and `up + δ ≤ 1`.
-/

namespace MtlxSpec.AlbedoTableCert

/-- The conservative-mode scale. -/
noncomputable def scale (up δ : ℝ) : ℝ := 1 / min 1 (up + δ)

theorem scale_ge_one (up δ : ℝ) (hp : 0 < up + δ) : 1 ≤ scale up δ := by
  unfold scale
  have hm : 0 < min 1 (up + δ) := lt_min one_pos hp
  rw [le_div_iff₀ hm, one_mul]
  exact min_le_left _ _

/-- The supplied joint-albedo bound makes the shared scaled response at most one. -/
theorem scaled_le_one (R T up δ : ℝ) (hE : R + T ≤ up) (hu : up ≤ 1)
    (hδ : 0 ≤ δ) (hp : 0 < up + δ) :
    scale up δ * R + scale up δ * T ≤ 1 := by
  unfold scale
  have hm : 0 < min 1 (up + δ) := lt_min one_pos hp
  rw [← mul_add, div_mul_eq_mul_div, one_mul, div_le_one hm]
  rcases le_total 1 (up + δ) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

/-- Lookup over the covering cells: if the exact input is in cell `i` (whose entry
bounds `E`), the maximum over any finite set of cells containing `i` bounds `E`. -/
theorem cell_lookup_sound {ι : Type*} (cells : Finset ι) (entry : ι → ℝ) (E : ℝ)
    (i : ι) (hi : i ∈ cells) (hE : E ≤ entry i) :
    E ≤ cells.sup' ⟨i, hi⟩ entry :=
  hE.trans (Finset.le_sup' entry hi)

/-- The reserve covers one final relative rounding of the scaled albedo: if the
computed value is within relative error `u` of `s (R + T)`, it stays at most one when
`u * up ≤ δ` (binary32 RNE: `u = 2⁻²⁴`, `δ = 10⁻³`). Uncapped case `up + δ ≤ 1`. -/
theorem scaled_rounded_le_one (R T up δ u v : ℝ) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hE : R + T ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hu0 : 0 ≤ u) (hres : u * up ≤ δ)
    (hv : |v - scale up δ * (R + T)| ≤ u * (scale up δ * (R + T))) :
    v ≤ 1 := by
  have hs : scale up δ = 1 / (up + δ) := by
    unfold scale; rw [min_eq_right hcap]
  have hsum : 0 ≤ R + T := add_nonneg hR hT
  have hx : scale up δ * (R + T) ≤ up / (up + δ) := by
    rw [hs, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hE hp.le
  have hv' : v ≤ (1 + u) * (scale up δ * (R + T)) := by
    have := (abs_le.mp hv).2; linarith
  have hfinal : (1 + u) * (up / (up + δ)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hp]; nlinarith
  calc v ≤ (1 + u) * (scale up δ * (R + T)) := hv'
    _ ≤ (1 + u) * (up / (up + δ)) := by
        apply mul_le_mul_of_nonneg_left hx; linarith
    _ ≤ 1 := hfinal

/-- Gradual-underflow-aware reserve: the additive error term cannot be
silently dropped when applying a binary32 global rounding bound. -/
theorem scaled_rounded_absolute_le_one (E up δ u a v : ℝ)
    (hE : E ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hu : 0 ≤ u) (hres : u * up + a * (up + δ) ≤ δ)
    (hv : |v - scale up δ * E| ≤ u * (scale up δ * E) + a) : v ≤ 1 := by
  have hs : scale up δ = 1 / (up + δ) := by
    unfold scale; rw [min_eq_right hcap]
  have hx : scale up δ * E ≤ up / (up + δ) := by
    rw [hs, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hE hp.le
  have hv' : v ≤ (1 + u) * (scale up δ * E) + a := by
    have := (abs_le.mp hv).2
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1 + u)
  have hb : (1 + u) * (up / (up + δ)) + a ≤ 1 := by
    have hn : (1 + u) * up + a * (up + δ) ≤ up + δ := by nlinarith
    have hd := (div_le_one hp).2 hn
    have hid : ((1 + u) * up + a * (up + δ)) / (up + δ) =
        (1 + u) * (up / (up + δ)) + a := by field_simp
    rwa [hid] at hd
  linarith

/-- The reserve also covers a *uniform relative* error of the binary32 lobe evaluation.
If each computed interface lobe is within relative factor `ρ` of its exact value, the
scaled sum is within relative `(ρ + u)` of the ideal scaled sum.  This is the formal
form of the previously measured-only `f32_lobe_error` link: the native test estimates
`ρ`, and this theorem says what the estimate must imply for energy. -/
theorem scaled_relative_lobe_error_le_one (R T up δ u ρ v : ℝ)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : R + T ≤ up) (hp : 0 < up + δ)
    (hcap : up + δ ≤ 1) (hu0 : 0 ≤ u) (hρ0 : 0 ≤ ρ)
    (hbudget : (ρ + u) * up ≤ δ)
    (hv : |v - scale up δ * (R + T)| ≤ (ρ + u) * (scale up δ * (R + T))) :
    v ≤ 1 := by
  have hs : scale up δ = 1 / (up + δ) := by
    unfold scale; rw [min_eq_right hcap]
  have hs0 : 0 ≤ scale up δ := by rw [hs]; positivity
  have hsum : 0 ≤ R + T := add_nonneg hR hT
  have hsx : 0 ≤ scale up δ * (R + T) := mul_nonneg hs0 hsum
  have hv' : v ≤ (1 + ρ + u) * (scale up δ * (R + T)) := by
    have h := (abs_le.mp hv).2
    nlinarith
  have hx : scale up δ * (R + T) ≤ up / (up + δ) := by
    rw [hs, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hE hp.le
  have hfinal : (1 + ρ + u) * (up / (up + δ)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hp]
    nlinarith
  calc v ≤ (1 + ρ + u) * (scale up δ * (R + T)) := hv'
    _ ≤ (1 + ρ + u) * (up / (up + δ)) :=
        mul_le_mul_of_nonneg_left hx (by nlinarith)
    _ ≤ 1 := hfinal

/-- The measured native lobe bound (`f32_lobe_error`: at most 2.56e-4 relative), the
binary32 unit roundoff and the 1e-3 reserve satisfy the budget of the theorem above
for every table entry.  The 2.56e-4 is still an empirical estimate, not a proof. -/
theorem native_lobe_budget_ok (up ρ : ℝ) (hu : up ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 256 / 1000000) :
    (ρ + (2:ℝ)⁻¹ ^ 24) * up ≤ 1 / 1000 := by
  have hu24 : (2:ℝ)⁻¹ ^ 24 ≤ 1 / 1000000 := by norm_num
  have hsum : ρ + (2:ℝ)⁻¹ ^ 24 ≤ 257 / 1000000 := by nlinarith
  have hnonneg : 0 ≤ ρ + (2:ℝ)⁻¹ ^ 24 := by positivity
  have h1 : (ρ + (2:ℝ)⁻¹ ^ 24) * up ≤ (ρ + (2:ℝ)⁻¹ ^ 24) * 1 :=
    mul_le_mul_of_nonneg_left hu hnonneg
  nlinarith

/-- The concrete native constants satisfy the reserve condition for every table entry
`up ≤ 1`: `2⁻²⁴ * up ≤ 10⁻³`. -/
theorem native_reserve_ok (up : ℝ) (hu : up ≤ 1) :
    (2:ℝ)⁻¹ ^ 24 * up ≤ 1 / 1000 := by
  have : (2:ℝ)⁻¹ ^ 24 * up ≤ (2:ℝ)⁻¹ ^ 24 * 1 :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  linarith [show (2:ℝ)⁻¹ ^ 24 * 1 ≤ 1 / 1000 by norm_num]

/-- Real-arithmetic native branch, including uncertified-cell fallback. -/
noncomputable def nativeScale (up δ : ℝ) : ℝ :=
  if 1 ≤ up then 1 else scale up δ

/-- Fallback needs a separate single-scatter budget; certified cells use the oracle. -/
theorem native_scaled_le_one (R T up δ : ℝ)
    (hfallback : 1 ≤ up → R + T ≤ 1)
    (hcert : up < 1 → R + T ≤ up)
    (hp : 0 < up + δ) (hδ : 0 ≤ δ) :
    nativeScale up δ * R + nativeScale up δ * T ≤ 1 := by
  unfold nativeScale
  split_ifs with h
  · simpa using hfallback h
  · exact scaled_le_one R T up δ (hcert (lt_of_not_ge h))
      (le_of_lt (lt_of_not_ge h)) hδ hp

/-- For the capped/fallback case the real scaled energy needs its own rounding
headroom. The reserve theorem alone only handles the uncapped case. -/
theorem rounded_with_headroom (E u v : ℝ)
    (hbudget : (1 + u) * E ≤ 1) (hv : |v - E| ≤ u * E) : v ≤ 1 := by
  have h := (abs_le.mp hv).2
  nlinarith

/-- A generic relative-error enclosure cannot certify the scale-one boundary.
This is a model counterexample, not a claim about one correctly rounded RNE step. -/
theorem relative_error_without_headroom_counterexample :
    |(1001 / 1000 : ℝ) - 1| ≤ (1 / 1000 : ℝ) * 1 ∧
      (1 : ℝ) < 1001 / 1000 := by norm_num

open MeasureTheory in
/-- The exact single-scatter interface albedo is at most one: against any probability
measure of microfacet normals (the visible-normal density), a Fresnel split `F` in
[0,1] of masking ratios `a, b` in [0,1] (reflection / refraction `G2/G1`) integrates
to at most one. This justifies clamping the table at 1 and the uncertified fallback
`s = 1` (plain single scatter). -/
theorem interface_albedo_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F a b : Ω → ℝ)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1) (ha0 : ∀ x, 0 ≤ a x) (ha1 : ∀ x, a x ≤ 1)
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) :
    ∫ x, (F x * a x + (1 - F x) * b x) ∂μ ≤ 1 := by
  have hpt : ∀ x, F x * a x + (1 - F x) * b x ≤ 1 := by
    intro x
    have h1 : F x * a x ≤ F x := by nlinarith [hF0 x, ha1 x]
    have h2 : (1 - F x) * b x ≤ 1 - F x := by nlinarith [hF1 x, hb1 x]
    linarith
  calc ∫ x, (F x * a x + (1 - F x) * b x) ∂μ ≤ ∫ _x, (1:ℝ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by
            show (0:ℝ) ≤ F x * a x + (1 - F x) * b x
            exact add_nonneg (mul_nonneg (hF0 x) (ha0 x))
              (mul_nonneg (by linarith [hF1 x]) (hb0 x)))
          (integrable_const 1) (Filter.Eventually.of_forall hpt)
    _ = 1 := by simp

/-- Albedo-scaled layering is conservative when the attenuation uses an upper bound of
the top lobe's albedo: if the top reflects `R ≤ A ≤ 1` and the base (any passive
response) has albedo `B ≤ 1`, the layer `R + (1 - A) B` stays at most one. This is the
argument behind conservative mode's attenuation by at least the (sampled) specular
albedo; the sampled value itself is not certified. -/
theorem layered_le_one (R A B : ℝ) (hR : R ≤ A) (hA : A ≤ 1) (hB : B ≤ 1) :
    R + (1 - A) * B ≤ 1 := by
  have h1 : (1 - A) * B ≤ 1 - A := by
    have : 0 ≤ 1 - A := by linarith
    nlinarith
  linarith

/-- The actual conservative layer path: a top reflectance bounded by an albedo upper
bound `A`, over a base that is itself a scaled passive interface.  The base budget is
`scaled_le_one`; the layer composition is `layered_le_one`.  `A` is the sampled
directional albedo in the native code, so `hRA` is an oracle hypothesis, not a certified
claim about that sampler. -/
theorem layered_conservative_le_one (Rt A Rb Tb up δ : ℝ)
    (hRA : Rt ≤ A) (hA : A ≤ 1)
    (hE : Rb + Tb ≤ up) (hu : up ≤ 1)
    (hδ : 0 ≤ δ) (hp : 0 < up + δ) :
    Rt + (1 - A) * (scale up δ * Rb + scale up δ * Tb) ≤ 1 := by
  have hB : scale up δ * Rb + scale up δ * Tb ≤ 1 :=
    scaled_le_one Rb Tb up δ hE hu hδ hp
  exact layered_le_one Rt A (scale up δ * Rb + scale up δ * Tb) hRA hA hB

end MtlxSpec.AlbedoTableCert
