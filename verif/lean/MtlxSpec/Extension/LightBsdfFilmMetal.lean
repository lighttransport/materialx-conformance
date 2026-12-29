import MtlxSpec.ThinFilmSubstrate
import MtlxSpec.Extension.LightBsdfFilm

/-! EXT-SUPPORT: EXT-004 — complex Airy power of a lossless film on a passive base.
All phase and square-root identities are in real arithmetic. -/
namespace MtlxSpec.Extension.LightBsdfFilm
open Complex
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- SPEC: LightRT lightbsdf.h lb_airy_c, including the small-denominator branch. -/
noncomputable def airyComplex (r : ℝ) (z : ℂ) : ℝ :=
  let d := normSq (1 + (r : ℂ)*z)
  if 1/10^12 < d then normSq ((r : ℂ)+z) / d else 1

theorem airyComplex_gap (r : ℝ) (z : ℂ) :
    normSq (1 + (r : ℂ)*z) - normSq ((r : ℂ)+z) =
    (1-r^2)*(1-normSq z) := by
  simp [normSq_apply]
  ring

theorem airyComplex_guarded_mem (r : ℝ) (z : ℂ) (hr : r^2 ≤ 1) (hz : normSq z ≤ 1) :
    airyComplex r z ∈ Set.Icc (0:ℝ) 1 := by
  unfold airyComplex
  dsimp only
  split
  next h =>
    have hd : 0 < normSq (1 + (r : ℂ)*z) := lt_trans (by norm_num) h
    exact ⟨div_nonneg (normSq_nonneg _) hd.le, (div_le_one hd).mpr
      (sub_nonneg.mp ((airyComplex_gap r z).symm ▸
        mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hz) :
        0 ≤ normSq (1 + (r : ℂ)*z) - normSq ((r : ℂ)+z)))⟩
  exact ⟨zero_le_one, le_rfl⟩

theorem airyComplex_phase_invariant_norm (z : ℂ) (φ : ℝ) :
    normSq (z * exp ((φ : ℂ)*I)) = normSq z := by
  rw [normSq_mul, ← Complex.sq_norm (exp _), norm_exp_ofReal_mul_I]
  simp

/-- SPEC: LightRT lightbsdf.h lb_film_metal. The p convention reverses both
interface signs, leaving the Airy power unchanged. -/
noncomputable def polarized (u a : ℝ) (y : ℂ) (φ : ℝ) : ℝ :=
  airyComplex (amp u a) (admittanceReflection a y * exp ((φ : ℂ)*I))

theorem polarized_mem (u a : ℝ) (y : ℂ) (φ : ℝ) (hu : 0 ≤ u) (ha : 0 < a)
    (hy : 0 ≤ y.re) : polarized u a y φ ∈ Set.Icc (0:ℝ) 1 := by
  apply airyComplex_guarded_mem _ _ (amp_sq_le_one hu ha.le)
  rw [airyComplex_phase_invariant_norm]
  exact admittanceReflection_power_le_one _ _ ha.le hy (passive_interface_nonzero a y ha hy)

/-- The unguarded optical amplitudes telescope at zero phase. -/
theorem bare_amplitude (u a : ℝ) (y : ℂ) (hu : 0 < u) (ha : 0 < a) (hy : 0 ≤ y.re) :
    ((amp u a : ℂ) + admittanceReflection a y) /
      (1 + (amp u a : ℂ) * admittanceReflection a y) = admittanceReflection u y := by
  have h1 := passive_interface_nonzero u y hu hy
  have h2 := passive_interface_nonzero a y ha hy
  have h3 : (u:ℂ)+a ≠ 0 := by exact_mod_cast (add_pos hu ha).ne'
  have h4 : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold amp admittanceReflection
  push_cast
  have hden : 1 + ((u:ℂ)-a)/(u+a)*((a:ℂ)-y)/(a+y) =
      2*a*((u:ℂ)+y)/(((u:ℂ)+a)*(a+y)) := by field_simp; ring
  rw [show ((u:ℂ)-a)/(u+a)*(((a:ℂ)-y)/(a+y)) =
    ((u:ℂ)-a)/(u+a)*((a:ℂ)-y)/(a+y) by ring, hden]
  field_simp
  ring

/-- SPEC: LightRT lightbsdf.h lb_metal_index, with edge 13/20. -/
noncomputable def metalN (r : ℝ) : ℝ :=
  13/20 * (1-r)/(1+r) + 7/20 * (1+Real.sqrt r)/(1-Real.sqrt r)

/-- SPEC: LightRT lightbsdf.h lb_metal_index, numerator before the guard. -/
def extinctionNum (r n : ℝ) : ℝ := r*(n+1)^2-(n-1)^2

noncomputable def metalK (r : ℝ) : ℝ :=
  Real.sqrt (max 0 (extinctionNum r (metalN r) / (1-r)))

theorem metalN_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : 0 < metalN r := by
  have ht : Real.sqrt r < 1 := by nlinarith [Real.sq_sqrt h0]
  unfold metalN
  have := sub_pos.mpr h1
  have := sub_pos.mpr ht
  positivity

theorem extinction_nonneg {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    0 ≤ extinctionNum r (metalN r) := by
  let t := Real.sqrt r
  have ht : t < 1 := by unfold t; nlinarith [Real.sq_sqrt h0]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = r := Real.sq_sqrt h0
  have hd : 0 < 1-t := by linarith
  have hr : 0 < 1+r := by linarith
  have hlo : (1-t) ≤ metalN r * (1+t) := by
    unfold metalN
    change 1-t ≤ (13/20 * (1-r)/(1+r) + 7/20 * (1+t)/(1-t)) * (1+t)
    field_simp
    rw [← ht2]
    nlinarith [mul_nonneg ht0 (sq_nonneg (1-t)), pow_nonneg ht0 3]
  have hhi : metalN r * (1-t) ≤ 1+t := by
    unfold metalN
    change (13/20 * (1-r)/(1+r) + 7/20 * (1+t)/(1-t)) * (1-t) ≤ 1+t
    field_simp
    rw [← ht2]
    nlinarith [pow_nonneg ht0 3]
  have := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  unfold extinctionNum
  linear_combination this + (metalN r + 1)^2 * ht2

theorem metalF0 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ((metalN r-1)^2 + metalK r^2) / ((metalN r+1)^2 + metalK r^2) = r := by
  have hn := metalN_pos h0 h1
  have hd := sub_pos.mpr h1
  have hk : metalK r ^ 2 = extinctionNum r (metalN r) / (1-r) := by
    have := div_nonneg (extinction_nonneg h0 h1) hd.le
    rw [metalK, max_eq_right this, Real.sq_sqrt this]
  rw [div_eq_iff (by positivity), hk]
  unfold extinctionNum
  field_simp
  ring


/-- SPEC: LightRT lightbsdf.h lb_film_metal. q is the passive normal wave.
The C p amplitude uses the opposite sign on both faces. -/
noncomputable def metalPower (n k c nf d nm : ℝ) : ℝ :=
  let t := 1-c^2
  let q := passiveNormalWave n k t
  let f := Real.sqrt (1-t/nf^2)
  let φ := 4*Real.pi*nf*d*f/nm
  if f = 0 then 1 else
    unpolarizedFilmPower (polarized c (nf*f) q φ)
      (if q = 0 then 1 else polarized (1/c) (nf/f) (substratePAdmittance q t) φ)

theorem metalPower_mem (n k c nf d nm : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hf : 1 ≤ nf) :
    metalPower n k c nf d nm ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < nf := by linarith
  have ht : 0 ≤ 1-c^2 := by nlinarith
  unfold metalPower
  dsimp only
  split
  · exact ⟨zero_le_one, le_rfl⟩
  next h =>
    have hp := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    have hq := passiveNormalWave_re_nonneg n k (1-c^2)
    refine unpolarizedFilmPower_range _ _ (polarized_mem _ _ _ _ hc (mul_pos hn hp) hq) ?_
    split
    · exact ⟨zero_le_one, le_rfl⟩
    exact polarized_mem _ _ _ _ (by positivity) (div_pos hn hp)
      (substratePAdmittance_passive _ _ hq ht)

/-- Both polarizations at a regular zero-phase interface reduce to bare power.
The guard is separate because it rounds an ill-conditioned quotient up to one. -/
theorem polarized_zero (u a : ℝ) (y : ℂ) (hu : 0 < u) (ha : 0 < a) (hy : 0 ≤ y.re)
    (hd : 1/10^12 < normSq (1 + (amp u a : ℂ) * admittanceReflection a y)) :
    polarized u a y 0 = normSq (admittanceReflection u y) := by
  simp only [polarized, ofReal_zero, zero_mul, exp_zero, mul_one, airyComplex, ite_eq_left hd]
  rw [← normSq_div, bare_amplitude u a y hu ha hy]

theorem p_amplitude (nf f : ℝ) (q N : ℂ) (t : ℝ) (hf : 0 < f) (hq : q ≠ 0)
    (hs : q^2 + (t:ℂ) = N^2) :
    (N^2 * f - nf*q) / (N^2 * f + nf*q) =
      -admittanceReflection (nf/f) (substratePAdmittance q t) := by
  rw [substratePAdmittance_eq N q t hq hs, admittanceReflection, ofReal_div]
  have hf' : (f:ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  rw [← neg_div, neg_sub, ← div_mul_div_cancel₀ (show (f:ℂ) * q ≠ 0 from mul_ne_zero hf' hq)]
  field_simp
  ring

theorem metalIndex_clamped (x : ℝ) :
    let r := min (999/1000 : ℝ) (max 0 x)
    0 < metalN r ∧ 0 ≤ metalK r ∧
    ((metalN r-1)^2 + metalK r^2) / ((metalN r+1)^2 + metalK r^2) = r := by
  intro r
  have h0 : 0 ≤ r := le_min (by norm_num) (le_max_left _ _)
  have h1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  exact ⟨metalN_pos h0 h1, Real.sqrt_nonneg _, metalF0 h0 h1⟩

theorem airyComplex_sign (r : ℝ) (z : ℂ) :
    airyComplex (-r) (-z) = airyComplex r z := by
  simp only [airyComplex, ofReal_neg, neg_mul_neg, ← neg_add, normSq_neg]

theorem metalPower_zero (n k c nf nm : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hn : 0 < nf) :
    let t := 1-c^2
    let q := passiveNormalWave n k t
    let f := Real.sqrt (1-t/nf^2)
    let p := substratePAdmittance q t
    0 < f → q ≠ 0 →
    1/10^12 < normSq (1 + (amp c (nf*f) : ℂ) * admittanceReflection (nf*f) q) →
    1/10^12 < normSq (1 + (amp (1/c) (nf/f) : ℂ) * admittanceReflection (nf/f) p) →
    metalPower n k c nf 0 nm = unpolarizedFilmPower
      (normSq (admittanceReflection c q)) (normSq (admittanceReflection (1/c) p)) := by
  intro t q f p hf hq hs hp
  have hy : 0 ≤ q.re := passiveNormalWave_re_nonneg _ _ _
  have hz : 0 ≤ p.re := substratePAdmittance_passive _ _ hy (show 0 ≤ t by unfold t; nlinarith)
  simp only [metalPower, mul_zero, zero_mul, zero_div]
  rw [ite_eq_right hf.ne', ite_eq_right hq,
    polarized_zero _ _ _ hc (mul_pos hn hf) hy hs,
    polarized_zero _ _ _ (one_div_pos.mpr hc) (div_pos hn hf) hz hp]

end MtlxSpec.Extension.LightBsdfFilm
