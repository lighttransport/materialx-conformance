import Mathlib

/-!
EXT-SUPPORT: EXT-001 — the law of the sampling coordinates `(u2, ψ)` (`hlaw`).

Sampling uses `(u1, u2)` uniform on the unit square, azimuth `φ = 2π·u1`, and the
reflected angle `ψ = |π − φ|` (the bad set is symmetric under `φ ↦ 2π − φ`).  This module
proves that `(u1, u2) ↦ (u2, ψ)` pushes the uniform law on `[0,1]²` forward to the uniform
law on `[0,1] × [0,π]` — exactly the `hlaw` hypothesis of the cap-mass certificates.

The 1-D step is proved through the distribution function (`Measure.ext_of_Iic`):
`P(|π − 2πU| ≤ a) = a/π` for `0 ≤ a ≤ π`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Set

/-- Reflected azimuth `ψ = |π − 2π·u1|`. -/
noncomputable def psiOf (u : ℝ) : ℝ := |Real.pi - 2 * Real.pi * u|

theorem psiOf_measurable : Measurable psiOf := by
  unfold psiOf; fun_prop

theorem psiOf_preimage_Iic (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi) :
    psiOf ⁻¹' Iic a ∩ Icc 0 1 = Icc ((Real.pi - a) / (2 * Real.pi)) ((Real.pi + a) / (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, psiOf, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    constructor
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)] at h2
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-- 1-D law: `ψ = |π − 2π U|` is uniform on `[0,π]`. -/
theorem psi_law : (volume.restrict (Icc (0 : ℝ) 1)).map psiOf =
    ENNReal.ofReal (1 / Real.pi) • volume.restrict (Icc (0 : ℝ) Real.pi) := by
  have hπ := Real.pi_pos
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply psiOf_measurable measurableSet_Iic,
    Measure.restrict_apply (psiOf_measurable measurableSet_Iic),
    Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  by_cases ha0 : a < 0
  · have h1 : psiOf ⁻¹' Iic a ∩ Icc 0 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩; have : 0 ≤ psiOf u := abs_nonneg _
      linarith
    have h2 : Iic a ∩ Icc 0 Real.pi = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h, h', -⟩; linarith
    rw [h1, h2]; simp
  · push Not at ha0
    by_cases ha1 : a ≤ Real.pi
    · rw [psiOf_preimage_Iic a ha0 ha1]
      have h2 : Iic a ∩ Icc 0 Real.pi = Icc 0 a := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
        · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith⟩
      rw [h2, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    · push Not at ha1
      have h1 : psiOf ⁻¹' Iic a ∩ Icc 0 1 = Icc 0 1 := by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, psiOf]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro ⟨h0, h1⟩
          refine ⟨?_, h0, h1⟩
          have : |Real.pi - 2 * Real.pi * u| ≤ Real.pi := by
            rw [abs_le]; constructor <;> nlinarith
          exact le_trans this ha1.le
      have h2 : Iic a ∩ Icc 0 Real.pi = Icc 0 Real.pi := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro ⟨h0, h1⟩; exact ⟨by linarith, h0, h1⟩
      rw [h1, h2, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

end MtlxSpec.LobeError
