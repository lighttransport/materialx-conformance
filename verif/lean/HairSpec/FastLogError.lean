import HairSpec.FastRigor

/-!
# Log-domain error composition for the fast longitudinal kernel

The fast kernel evaluates the longitudinal lobe in log space,

    exp (-(s_i·s_o)/v + logI0 - log(2v) - logSinh),

where `logI0` and `logSinh` approximate `log I₀` and `log sinh`. This module
proves the exact log identity and shows that log-domain errors `ε₁`, `ε₂`
translate into a relative error `exp(ε₁+ε₂) - 1` of the kernel value. The
`sinh` term is then discharged with `log_sinh_asymptotic_error`; only the
`log I₀` asymptotic remains empirical. No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- `|exp t - 1| ≤ exp |t| - 1`. -/
theorem abs_exp_sub_one_le_exp_abs (t : ℝ) : |exp t - 1| ≤ exp |t| - 1 := by
  rcases le_or_gt 0 t with ht | ht
  · have h1 : 0 ≤ exp t - 1 := by linarith [Real.one_le_exp ht]
    rw [abs_of_nonneg h1, abs_of_nonneg ht]
  · have hneg : |t| = -t := abs_of_neg ht
    have ht1 : exp t < 1 := by
      have := Real.exp_lt_exp.mpr ht
      simpa using this
    rw [hneg, abs_of_neg (by linarith)]
    have hsum : 2 ≤ exp t + exp (-t) := by
      have h1 := Real.add_one_le_exp t
      have h2 := Real.add_one_le_exp (-t)
      linarith
    linarith

/-- Log-domain perturbation bound: an exponent perturbation of size at most
`ε` changes `exp` by at most the relative factor `exp ε - 1`. -/
theorem exp_error_of_log_error {E E' ε : ℝ} (hε : |E' - E| ≤ ε) :
    |exp E' - exp E| ≤ exp E * (exp ε - 1) := by
  have hsplit : exp E' - exp E = exp E * (exp (E' - E) - 1) := by
    rw [Real.exp_sub]
    field_simp
  rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos E)]
  have h := abs_exp_sub_one_le_exp_abs (E' - E)
  have habs : exp |E' - E| ≤ exp ε := Real.exp_le_exp.mpr hε
  have hbound : |exp (E' - E) - 1| ≤ exp ε - 1 := h.trans (sub_le_sub_right habs 1)
  exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos E).le

/-- The exact log form of the longitudinal kernel. -/
theorem exp_hairMp_log {v si ci so co : ℝ} (hv : 0 < v) :
    exp (-(si * so) / v + log (hairBesselI0 (ci * co / v)) - log (2 * v) -
        log (sinh (1 / v))) = hairMp v si ci so co := by
  unfold hairMp
  have hI0 : 0 < hairBesselI0 (ci * co / v) := hairBesselI0_pos _
  have h2v : 0 < 2 * v := by positivity
  have hS : 0 < sinh (1 / v) := Real.sinh_pos_iff.mpr (by positivity)
  rw [show -(si * so) / v + log (hairBesselI0 (ci * co / v)) - log (2 * v) -
        log (sinh (1 / v))
      = (-(si * so) / v + log (hairBesselI0 (ci * co / v))) + (-log (2 * v)) +
        (-log (sinh (1 / v))) by ring]
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
    Real.exp_log hI0, Real.exp_log h2v, Real.exp_log hS]
  ring

/-- Error propagation for the fast longitudinal kernel: log errors `ε₁` in `I₀`
and `ε₂` in `sinh` give relative kernel error at most `exp(ε₁+ε₂) - 1`. -/
theorem hairMp_log_error {v si ci so co logI0' logSinh' ε₁ ε₂ : ℝ}
    (hv : 0 < v)
    (h₁ : |logI0' - log (hairBesselI0 (ci * co / v))| ≤ ε₁)
    (h₂ : |logSinh' - log (sinh (1 / v))| ≤ ε₂) :
    |exp (-(si * so) / v + logI0' - log (2 * v) - logSinh') -
        hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (ε₁ + ε₂) - 1) := by
  have hE := exp_hairMp_log (v := v) (si := si) (ci := ci) (so := so) (co := co) hv
  have hε : |(-(si * so) / v + logI0' - log (2 * v) - logSinh') -
      (-(si * so) / v + log (hairBesselI0 (ci * co / v)) - log (2 * v) -
        log (sinh (1 / v)))| ≤ ε₁ + ε₂ := by
    have heq : (-(si * so) / v + logI0' - log (2 * v) - logSinh') -
        (-(si * so) / v + log (hairBesselI0 (ci * co / v)) - log (2 * v) -
          log (sinh (1 / v)))
        = (logI0' - log (hairBesselI0 (ci * co / v))) -
          (logSinh' - log (sinh (1 / v))) := by ring
    rw [heq]
    calc
      |(logI0' - log (hairBesselI0 (ci * co / v))) -
          (logSinh' - log (sinh (1 / v)))|
          = |(logI0' - log (hairBesselI0 (ci * co / v))) +
              (-(logSinh' - log (sinh (1 / v))))| := by ring_nf
      _ ≤ |logI0' - log (hairBesselI0 (ci * co / v))| +
            |-(logSinh' - log (sinh (1 / v)))| := abs_add_le _ _
      _ = |logI0' - log (hairBesselI0 (ci * co / v))| +
            |logSinh' - log (sinh (1 / v))| := by rw [abs_neg]
      _ ≤ ε₁ + ε₂ := by linarith
  have h := exp_error_of_log_error hε
  rwa [hE] at h

/-- Specialization to the shipped `sinh` asymptotic (`1/v ≥ 4`): only the
`I₀` log error `ε₁` remains. -/
theorem hairMp_log_error_sinh {v si ci so co logI0' ε₁ : ℝ} (hv : 0 < v)
    (hy : 4 ≤ 1 / v)
    (h₁ : |logI0' - log (hairBesselI0 (ci * co / v))| ≤ ε₁) :
    |exp (-(si * so) / v + logI0' - log (2 * v) - (1 / v - log 2)) -
        hairMp v si ci so co| ≤
      hairMp v si ci so co * (exp (ε₁ + 1 / 128) - 1) :=
  hairMp_log_error hv h₁ (log_sinh_asymptotic_error hy)

end HairSpec
