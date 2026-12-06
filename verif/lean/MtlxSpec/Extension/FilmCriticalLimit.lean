import MtlxSpec.ThinFilmSubstrate

/-!
EXT-SUPPORT: EXT-001 — lossless film critical limit.

At a lossless substrate (`eta = extinction = 0`), the principal outgoing normal
wave for tangential squared wave number `t ≥ 0` is purely imaginary with
magnitude `sqrt t`: the critical/Total-Internal-Reflection limit where the wave
is evanescent and carries no normal real propagation. This complements the
existing passive-substrate and critical-interface bounds.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

open Complex

/-- In the lossless critical limit the normal wave has zero real part. -/
theorem passiveNormalWave_lossless_critical_re (t : ℝ) (ht : 0 ≤ t) :
    (passiveNormalWave 0 0 t).re = 0 := by
  unfold passiveNormalWave
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simp_all [abs_of_nonneg ht]

/-- In the lossless critical limit the normal wave is `I * sqrt t` in imaginary
magnitude. -/
theorem passiveNormalWave_lossless_critical_im (t : ℝ) (ht : 0 ≤ t) :
    (passiveNormalWave 0 0 t).im = Real.sqrt t := by
  unfold passiveNormalWave
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simp_all [abs_of_nonneg ht]

/-- Combined form: the lossless critical normal wave is exactly `I * sqrt t`. -/
theorem passiveNormalWave_lossless_critical (t : ℝ) (ht : 0 ≤ t) :
    passiveNormalWave 0 0 t = Complex.I * (Real.sqrt t : ℂ) := by
  apply Complex.ext
  · simp [passiveNormalWave_lossless_critical_re t ht]
  · simp [passiveNormalWave_lossless_critical_im t ht]

/-- At zero tangential wave number the p admittance is the substrate index. -/
theorem substratePAdmittance_zero (q : ℂ) : substratePAdmittance q 0 = q := by
  unfold substratePAdmittance
  simp

/-- At the lossless critical normal wave `I * sqrt t` the p admittance vanishes. -/
theorem substratePAdmittance_lossless_critical (t : ℝ) (ht : 0 < t) :
    substratePAdmittance (Complex.I * (Real.sqrt t : ℂ)) t = 0 := by
  unfold substratePAdmittance
  have hs : (Real.sqrt t : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos_of_pos ht))
  have hsq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast (Real.sq_sqrt ht.le)
  field_simp [hs]
  rw [show (Complex.I : ℂ) ^ 2 = -1 by simp [Complex.I_mul_I], hsq]
  ring

theorem passiveNormalWave_lossless_zero_t : passiveNormalWave 0 0 0 = 0 := by
  simp [passiveNormalWave]

end MtlxSpec
