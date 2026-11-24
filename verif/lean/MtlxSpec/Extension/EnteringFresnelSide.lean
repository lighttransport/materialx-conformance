import Mathlib
import MtlxSpec.Extension.ConcreteFlChain

/-!
EXT-SUPPORT: EXT-001 — side conditions of the entering-IOR Fresnel Fl chain.

For η = 2/3 and incidence c > 0, the Snell cosine t > 0 and both Fresnel
denominators are positive; hence the `div_Fl` nonzero premise is provable
algebraically rather than assumed.  This discharges part of the remaining
side-condition obligations of `fresnelRsFlChain`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Real

/-- The Snell radicand is positive for the entering IOR pair. -/
theorem entering_radicand_pos (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < 1 - ((2 / 3 : ℝ) ^ 2) * (1 - c ^ 2) := by
  have hc2le : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - c), sq_nonneg c]
  nlinarith

/-- Both Fresnel denominators are strictly positive for entering incidence. -/
theorem entering_den_pos (c t : ℝ) (hc0 : 0 < c) (ht0 : 0 < t) :
    0 < (2 / 3 : ℝ) * c + t ∧ 0 < c + (2 / 3 : ℝ) * t := by
  constructor <;> nlinarith [mul_pos (by norm_num : (0 : ℝ) < 2 / 3) hc0]

/-- The transmitted cosine is positive whenever the radicand is positive. -/
theorem entering_t_pos (c t : ℝ) (htsq : t * t = 1 - ((2 / 3 : ℝ) ^ 2) * (1 - c ^ 2))
    (htnonneg : 0 ≤ t) (hc0 : 0 < c) (hc1 : c ≤ 1) : 0 < t := by
  have hpos := entering_radicand_pos c hc0 hc1
  have ht2pos : 0 < t * t := by nlinarith
  nlinarith [sq_nonneg t]

end MtlxSpec.LobeError
