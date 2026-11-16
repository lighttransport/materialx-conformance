import MtlxSpec.ThinFilmPassivity
import Mathlib.Analysis.RCLike.Sqrt

/-!
# Passive polarized substrates and nondegenerate film interfaces
SPEC: MaterialX.PBRSpec.md L572-590
The outgoing principal root is used for the normal wave number of a passive
complex-index substrate. Its s admittance is q; its p admittance is n²/q.
The equivalent form q+t/q makes passivity explicit, with t the squared real
tangential wave number (Snell's invariant). The critical q=0 limit is separate.
-/
namespace MtlxSpec
open Complex

/-- SPEC: MaterialX.PBRSpec.md L572-590. Outgoing normal wave number. -/
noncomputable def passiveNormalWave (eta extinction tangentialSq : ℝ) : ℂ :=
  Complex.sqrt (((eta:ℂ)+I*(extinction:ℂ))^2-(tangentialSq:ℂ))

theorem passiveNormalWave_re_nonneg (eta extinction t : ℝ) :
    0 ≤ (passiveNormalWave eta extinction t).re := by
  unfold passiveNormalWave
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simp <;> positivity

theorem passiveNormalWave_im_nonneg (eta extinction t : ℝ) (he : 0 ≤ eta) (hk : 0 ≤ extinction) :
    0 ≤ (passiveNormalWave eta extinction t).im := by
  have hi : 0 ≤ (((eta:ℂ)+I*(extinction:ℂ))^2-(t:ℂ)).im := by
    simp [pow_two]
    positivity
  unfold passiveNormalWave
  rw [Complex.sqrt_eq_real_add_ite,if_pos hi]
  simp only [add_im,ofReal_im,mul_im,mul_re,I_re,I_im,ofReal_re,mul_zero,sub_zero,
    zero_mul,add_zero,zero_add,one_mul]
  positivity

theorem passiveNormalWave_snell (eta extinction t : ℝ) :
    (passiveNormalWave eta extinction t)^2+(t:ℂ)=((eta:ℂ)+I*(extinction:ℂ))^2 := by
  unfold passiveNormalWave Complex.sqrt
  have hs := Complex.cpow_nat_inv_pow (((eta:ℂ)+I*(extinction:ℂ))^2-(t:ℂ))
    (by norm_num : (2:Nat) ≠ 0)
  norm_num only [Nat.cast_ofNat] at hs
  simp only [one_div] at hs
  rw [hs]
  ring

/-- SPEC: MaterialX.PBRSpec.md L572-590. p admittance in passive-root coordinates. -/
noncomputable def substratePAdmittance (q : ℂ) (t : ℝ) : ℂ := q+(t:ℂ)/q

theorem substratePAdmittance_real (q : ℂ) (t : ℝ) :
    (substratePAdmittance q t).re=q.re+t*q.re/normSq q := by
  simp [substratePAdmittance,div_re]

theorem substratePAdmittance_passive (q : ℂ) (t : ℝ) (hq : 0 ≤ q.re) (ht : 0 ≤ t) :
    0 ≤ (substratePAdmittance q t).re := by
  rw [substratePAdmittance_real]
  exact add_nonneg hq (div_nonneg (mul_nonneg ht hq) (normSq_nonneg _))

theorem substratePAdmittance_eq (n q : ℂ) (t : ℝ) (hq : q ≠ 0)
    (hsnell : q^2+(t:ℂ)=n^2) : substratePAdmittance q t=n^2/q := by
  unfold substratePAdmittance
  rw [← hsnell]
  field_simp [hq]

/-- A positive incident propagating admittance makes the reflection denominator
nonzero for every passive transformed substrate. -/
theorem passive_interface_nonzero (a : ℝ) (y : ℂ) (ha : 0 < a) (hy : 0 ≤ y.re) :
    (a:ℂ)+y ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [add_re,ofReal_re,zero_re] at hr
  linarith

theorem film_reflected_power_range (incident a b c d : ℝ) (y : ℂ)
    (hi : 0 < incident) (hy : 0 ≤ y.re) (hdet : 0 ≤ a*d+b*c) :
    0 ≤ normSq (admittanceReflection incident (filmAdmittance a b c d y)) ∧
      normSq (admittanceReflection incident (filmAdmittance a b c d y)) ≤ 1 := by
  refine ⟨normSq_nonneg _,film_reflected_power_le_one _ _ _ _ _ _ hi.le hy hdet ?_⟩
  exact passive_interface_nonzero _ _ hi (filmAdmittance_passive _ _ _ _ _ hy hdet)

/-- Critical-angle transfer matrices have one zero off-diagonal coefficient;
this avoids division by the film's zero normal wave number. -/
theorem film_critical_passive (b c : ℝ) (y : ℂ) (hy : 0 ≤ y.re) (hbc : b*c=0) :
    0 ≤ (filmAdmittance 1 b c 1 y).re := by
  apply filmAdmittance_passive _ _ _ _ _ hy
  norm_num [hbc]

/-- The s-polarized passive-root substrate needs no assumed passivity premise. -/
theorem film_substrate_s_power_range (incident a b c d eta extinction t : ℝ)
    (hi : 0 < incident) (hdet : 0 ≤ a*d+b*c) :
    let y := passiveNormalWave eta extinction t
    0 ≤ normSq (admittanceReflection incident (filmAdmittance a b c d y)) ∧
      normSq (admittanceReflection incident (filmAdmittance a b c d y)) ≤ 1 :=
  film_reflected_power_range _ _ _ _ _ _ hi (passiveNormalWave_re_nonneg _ _ _) hdet

/-- p-polarized power is bounded after instantiating the physical substrate and
Snell invariant. q=0 is excluded from the physical n²/q convention. -/
theorem film_substrate_p_power_range (incident a b c d eta extinction t : ℝ)
    (hi : 0 < incident) (ht : 0 ≤ t) (hdet : 0 ≤ a*d+b*c)
    (hq : passiveNormalWave eta extinction t ≠ 0) :
    let n := (eta:ℂ)+I*(extinction:ℂ)
    let q := passiveNormalWave eta extinction t
    0 ≤ normSq (admittanceReflection incident (filmAdmittance a b c d (n^2/q))) ∧
      normSq (admittanceReflection incident (filmAdmittance a b c d (n^2/q))) ≤ 1 := by
  dsimp
  rw [← substratePAdmittance_eq _ _ _ hq (passiveNormalWave_snell _ _ _)]
  exact film_reflected_power_range _ _ _ _ _ _ hi
    (substratePAdmittance_passive _ _ (passiveNormalWave_re_nonneg _ _ _) ht) hdet

/-- SPEC: MaterialX.PBRSpec.md L572-590. Unpolarized channel power averages s/p. -/
noncomputable def unpolarizedFilmPower (rs rp : ℝ) : ℝ := (rs+rp)/2

theorem unpolarizedFilmPower_range (rs rp : ℝ) (hs : 0 ≤ rs ∧ rs ≤ 1) (hp : 0 ≤ rp ∧ rp ≤ 1) :
    0 ≤ unpolarizedFilmPower rs rp ∧ unpolarizedFilmPower rs rp ≤ 1 := by
  unfold unpolarizedFilmPower
  constructor <;> linarith [hs.1,hs.2,hp.1,hp.2]

end MtlxSpec
