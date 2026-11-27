import HairSpec.Basic

/-!
# Artist-facing hair absorption utilities

SPEC: PBRSpec L1328-1350 lists the ports of `deon_hair_absorption_from_melanin`
and `chiang_hair_absorption_from_color` but gives no equations.  The equations
here are transcribed from the shipped reference implementations
`libraries/pbrlib/genglsl/mx_chiang_hair_bsdf.glsl` and Blender/Cycles
`intern/cycles/kernel/osl/shaders/node_principled_hair_bsdf.osl`.  This is an
explicit denotation choice, recorded as a specification gap in the local notes.
No axioms, no `sorry`.

SPEC-ISSUE: HAIR-003 — the utility nodes have no equations in the specification.

EXT-SUPPORT: EXT-002 — the melanin and color absorption utilities are inputs to
the authored hair extension nodes.
-/

namespace HairSpec

open Real
open MtlxSpec

/-- Melanin concentration to optical depth, matching the GLSL reference. -/
noncomputable def hairMelaninAmount (concentration : ℝ) : ℝ :=
  -log (max (1 - concentration) (1 / 10000 : ℝ))

/-- d'Eon's absorption from melanin pigment colors. -/
noncomputable def hairAbsorptionFromMelanin
    (concentration redness : ℝ) (eumelanin pheomelanin : Spectrum) : Spectrum :=
  fun i =>
    let m := hairMelaninAmount concentration
    let e := m * (1 - redness)
    let p := m * redness
    max (e * (-log (eumelanin i)) + p * (-log (pheomelanin i))) 0

theorem hairAbsorptionFromMelanin_nonneg
    (concentration redness : ℝ) (eumelanin pheomelanin : Spectrum) (i : Fin 3) :
    0 ≤ hairAbsorptionFromMelanin concentration redness eumelanin pheomelanin i := by
  unfold hairAbsorptionFromMelanin
  exact le_max_right _ _

theorem hairMelaninAmount_nonneg (concentration : ℝ) (hc : 0 ≤ concentration) :
    0 ≤ hairMelaninAmount concentration := by
  unfold hairMelaninAmount
  have harg : max (1 - concentration) (1 / 10000 : ℝ) ≤ 1 := by
    apply max_le
    · linarith
    · norm_num
  have hargpos : 0 < max (1 - concentration) (1 / 10000 : ℝ) := by
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10000) (le_max_right _ _)
  exact neg_nonneg.mpr (Real.log_nonpos hargpos.le harg)

/-- Polynomial factor of the Chiang absorption-from-color fit, rewritten with
exact rational coefficients. -/
noncomputable def hairRoughnessFactor (beta : ℝ) : ℝ :=
  (5969 : ℝ) / 1000 - (215 : ℝ) / 1000 * beta +
    (2532 : ℝ) / 1000 * beta ^ 2 - (10730 : ℝ) / 1000 * beta ^ 3 +
    (5574 : ℝ) / 1000 * beta ^ 4 + (245 : ℝ) / 1000 * beta ^ 5

/-- Bernstein form on [0,1]; every coefficient is at least 27/8. -/
theorem hairRoughnessFactor_bernstein (beta : ℝ) :
    hairRoughnessFactor beta =
      (5969 : ℝ) / 1000 * (1 - beta) ^ 5 +
      5 * ((5926 : ℝ) / 1000) * beta * (1 - beta) ^ 4 +
      10 * ((61362 : ℝ) / 10000) * beta ^ 2 * (1 - beta) ^ 3 +
      10 * ((55266 : ℝ) / 10000) * beta ^ 3 * (1 - beta) ^ 2 +
      5 * ((4139 : ℝ) / 1000) * beta ^ 4 * (1 - beta) +
      (27 : ℝ) / 8 * beta ^ 5 := by
  unfold hairRoughnessFactor
  ring

theorem hairRoughnessFactor_pos (beta : ℝ) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1) :
    0 < hairRoughnessFactor beta := by
  rw [hairRoughnessFactor_bernstein]
  have h1mb : 0 ≤ 1 - beta := by linarith
  have hsum :
      (1 - beta) ^ 5 + 5 * beta * (1 - beta) ^ 4 +
        10 * beta ^ 2 * (1 - beta) ^ 3 +
        10 * beta ^ 3 * (1 - beta) ^ 2 +
        5 * beta ^ 4 * (1 - beta) + beta ^ 5 = 1 := by
    ring
  have ht0 : 0 ≤ (1 - beta) ^ 5 := by positivity
  have ht1 : 0 ≤ beta * (1 - beta) ^ 4 := by positivity
  have ht2 : 0 ≤ beta ^ 2 * (1 - beta) ^ 3 := by positivity
  have ht3 : 0 ≤ beta ^ 3 * (1 - beta) ^ 2 := by positivity
  have ht4 : 0 ≤ beta ^ 4 * (1 - beta) := by positivity
  have ht5 : 0 ≤ beta ^ 5 := by positivity
  have hge :
      (27 : ℝ) / 8 ≤
        (5969 : ℝ) / 1000 * (1 - beta) ^ 5 +
        5 * ((5926 : ℝ) / 1000) * beta * (1 - beta) ^ 4 +
        10 * ((61362 : ℝ) / 10000) * beta ^ 2 * (1 - beta) ^ 3 +
        10 * ((55266 : ℝ) / 10000) * beta ^ 3 * (1 - beta) ^ 2 +
        5 * ((4139 : ℝ) / 1000) * beta ^ 4 * (1 - beta) +
        (27 : ℝ) / 8 * beta ^ 5 := by
    nlinarith
  exact lt_of_lt_of_le (by norm_num) hge

/-- Chiang absorption from a desired scattering color. -/
noncomputable def hairAbsorptionFromColor (color : Spectrum) (beta : ℝ) : Spectrum :=
  fun i => (log (min (max (color i) (1 / 1000 : ℝ)) 1) / hairRoughnessFactor beta) ^ 2

theorem hairAbsorptionFromColor_nonneg (color : Spectrum) (beta : ℝ) (i : Fin 3) :
    0 ≤ hairAbsorptionFromColor color beta i := by
  unfold hairAbsorptionFromColor
  exact sq_nonneg _

theorem hairAbsorptionFromColor_white (beta : ℝ)
    (_hb0 : 0 ≤ beta) (_hb1 : beta ≤ 1) :
    hairAbsorptionFromColor (fun _ => 1) beta 0 = 0 := by
  unfold hairAbsorptionFromColor
  simp

/-- Melanin amount is monotone in concentration away from the clamp corner. -/
theorem hairMelaninAmount_mono {c₁ c₂ : ℝ}
    (_hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ (9999 / 10000 : ℝ)) (hle : c₁ ≤ c₂) :
    hairMelaninAmount c₁ ≤ hairMelaninAmount c₂ := by
  unfold hairMelaninAmount
  have hc₁hi : c₁ ≤ (9999 / 10000 : ℝ) := le_trans hle hc₂
  have hmax₁ : max (1 - c₁) (1 / 10000 : ℝ) = 1 - c₁ := by
    rw [max_eq_left]
    linarith
  have hmax₂ : max (1 - c₂) (1 / 10000 : ℝ) = 1 - c₂ := by
    rw [max_eq_left]
    linarith
  rw [hmax₁, hmax₂]
  have hpos₁ : 0 < 1 - c₂ := by linarith
  have harg : 1 - c₂ ≤ 1 - c₁ := by linarith
  have hlog := Real.log_le_log hpos₁ harg
  linarith

/-- Absorption from color is antitone in the authored color: darker colors
absorb more. Both colors are assumed inside the clamp range `[0.001, 1]`. -/
theorem hairAbsorptionFromColor_antitone (beta : ℝ) (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (c₁ c₂ : Spectrum) (i : Fin 3)
    (hc₁lo : (1 / 1000 : ℝ) ≤ c₁ i) (hc₁hi : c₁ i ≤ 1)
    (hc₂lo : (1 / 1000 : ℝ) ≤ c₂ i) (hc₂hi : c₂ i ≤ 1)
    (hle : c₁ i ≤ c₂ i) :
    hairAbsorptionFromColor c₂ beta i ≤ hairAbsorptionFromColor c₁ beta i := by
  have hkpos : 0 < hairRoughnessFactor beta := hairRoughnessFactor_pos beta hb0 hb1
  have hc₁min : min (max (c₁ i) (1 / 1000 : ℝ)) 1 = c₁ i := by
    rw [max_eq_left hc₁lo, min_eq_left hc₁hi]
  have hc₂min : min (max (c₂ i) (1 / 1000 : ℝ)) 1 = c₂ i := by
    rw [max_eq_left hc₂lo, min_eq_left hc₂hi]
  unfold hairAbsorptionFromColor
  rw [hc₁min, hc₂min]
  have hpos₁ : 0 < c₁ i := lt_of_lt_of_le (by norm_num) hc₁lo
  have hlog : log (c₁ i) ≤ log (c₂ i) := Real.log_le_log hpos₁ hle
  have hlog₂ : log (c₂ i) ≤ 0 := Real.log_nonpos (by positivity) hc₂hi
  have hsq : (log (c₂ i)) ^ 2 ≤ (log (c₁ i)) ^ 2 := by
    nlinarith
  have hk2pos : 0 < (hairRoughnessFactor beta) ^ 2 := sq_pos_of_pos hkpos
  calc
    (log (c₂ i) / hairRoughnessFactor beta) ^ 2 =
        (log (c₂ i)) ^ 2 / (hairRoughnessFactor beta) ^ 2 := by ring
    _ ≤ (log (c₁ i)) ^ 2 / (hairRoughnessFactor beta) ^ 2 :=
      div_le_div_of_nonneg_right hsq hk2pos.le
    _ = (log (c₁ i) / hairRoughnessFactor beta) ^ 2 := by ring

end HairSpec
