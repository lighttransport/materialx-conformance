import HairSpec.FastLogError

/-!
# Error propagation through the four-lobe hair response

The fast kernel approximates the crossing transmittance `T`, the longitudinal
factors `M_p` and the azimuthal factors `N_p`, while the Fresnel factor `F` is
computed exactly. This module proves that perturbations of these inputs
propagate boundedly through the four attenuation factors and the four-lobe
response sum. No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Triangle inequality for three terms. -/
theorem abs_add_three (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| := by
  calc
    |x + y + z| ≤ |x + y| + |z| := abs_add_le _ _
    _ ≤ |x| + |y| + |z| := by
      have := abs_add_le x y
      linarith

/-- Perturbation bound for a product of three factors. -/
theorem abs_mul_three_error {a a' m m' n n' α β γ A M N : ℝ}
    (hA : |a' - a| ≤ α) (hM : |m' - m| ≤ β) (hN : |n' - n| ≤ γ)
    (hA1 : |a| ≤ A) (hM1 : |m| ≤ M) (hM' : |m'| ≤ M)
    (_hN1 : |n| ≤ N) (hN' : |n'| ≤ N)
    (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (_hγ0 : 0 ≤ γ)
    (hA0 : 0 ≤ A) (hM0 : 0 ≤ M) (_hN0 : 0 ≤ N) :
    |a' * m' * n' - a * m * n| ≤ α * M * N + A * β * N + A * M * γ := by
  have hdecomp : a' * m' * n' - a * m * n =
      (a' - a) * m' * n' + a * (m' - m) * n' + a * m * (n' - n) := by ring
  rw [hdecomp]
  have h1 : |(a' - a) * m' * n'| ≤ α * M * N := by
    rw [abs_mul, abs_mul]
    have h : |a' - a| * |m'| ≤ α * M :=
      mul_le_mul hA hM' (abs_nonneg _) hα0
    exact mul_le_mul h hN' (abs_nonneg _) (by nlinarith [hα0, hM0])
  have h2 : |a * (m' - m) * n'| ≤ A * β * N := by
    rw [abs_mul, abs_mul]
    have h : |a| * |m' - m| ≤ A * β :=
      mul_le_mul hA1 hM (abs_nonneg _) hA0
    exact mul_le_mul h hN' (abs_nonneg _) (by nlinarith [hA0, hβ0])
  have h3 : |a * m * (n' - n)| ≤ A * M * γ := by
    rw [abs_mul, abs_mul]
    have h : |a| * |m| ≤ A * M :=
      mul_le_mul hA1 hM1 (abs_nonneg _) hA0
    exact mul_le_mul h hN (abs_nonneg _) (by nlinarith [hA0, hM0])
  exact le_trans (abs_add_three _ _ _) (by linarith [h1, h2, h3])

/-- The four hair lobes indexed by `Fin 4` (the order of `lobes`). -/
def hairLobeOf : Fin 4 → Lobe := ![.R, .TT, .TRT, .TRRT]

@[simp] theorem hairLobeOf_zero : hairLobeOf 0 = .R := rfl
@[simp] theorem hairLobeOf_one : hairLobeOf 1 = .TT := rfl
@[simp] theorem hairLobeOf_two : hairLobeOf 2 = .TRT := rfl
@[simp] theorem hairLobeOf_three : hairLobeOf 3 = .TRRT := rfl

/-- The four-lobe response with arbitrary per-lobe factors. -/
noncomputable def hairResponse (F T : ℝ) (M N : Lobe → ℝ) : ℝ :=
  ∑ i : Fin 4,
    hairAttenuation (hairLobeOf i) F T * M (hairLobeOf i) * N (hairLobeOf i)

/-- Attenuation error for the `TT` lobe. -/
theorem hairAttenuation_TT_error {F T T' ε c : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hε : |T' - T| ≤ ε) (hc : 0 < c) :
    |hairAttenuation .TT F T' - hairAttenuation .TT F T| ≤ ε * (3 + 3 / c ^ 2) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  simp only [hairAttenuation]
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (1 - F))]
  have hsq : (1 - F) ^ 2 ≤ 1 := by nlinarith
  have hcoef : (1 : ℝ) ≤ 3 + 3 / c ^ 2 := by
    have : 0 ≤ 3 / c ^ 2 := by positivity
    linarith
  calc
    (1 - F) ^ 2 * |T' - T| ≤ 1 * ε := by gcongr
    _ = ε := by ring
    _ ≤ ε * (3 + 3 / c ^ 2) := by
      calc ε = ε * 1 := by ring
        _ ≤ ε * (3 + 3 / c ^ 2) := by gcongr

/-- Attenuation error for the `TRT` lobe. -/
theorem hairAttenuation_TRT_error {F T T' ε c : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hT'0 : 0 ≤ T') (hT'1 : T' ≤ 1)
    (hε : |T' - T| ≤ ε) (hc : 0 < c) :
    |hairAttenuation .TRT F T' - hairAttenuation .TRT F T| ≤ ε * (3 + 3 / c ^ 2) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  change |(1 - F) ^ 2 * F * T' ^ 2 - (1 - F) ^ 2 * F * T ^ 2| ≤ _
  have hfac : (1 - F) ^ 2 * F * T' ^ 2 - (1 - F) ^ 2 * F * T ^ 2
      = (1 - F) ^ 2 * F * (T' ^ 2 - T ^ 2) := by ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (1 - F)),
    abs_of_nonneg hF0]
  have hT2 : |T' ^ 2 - T ^ 2| = |T' - T| * |T' + T| := by
    rw [← abs_mul]
    ring_nf
  rw [hT2]
  have hsum : |T' + T| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hsq : (1 - F) ^ 2 ≤ 1 := by nlinarith
  have hcoef : (2 : ℝ) ≤ 3 + 3 / c ^ 2 := by
    have : 0 ≤ 3 / c ^ 2 := by positivity
    linarith
  calc
    (1 - F) ^ 2 * F * (|T' - T| * |T' + T|) ≤ 1 * 1 * (ε * 2) := by gcongr
    _ = 2 * ε := by ring
    _ ≤ ε * (3 + 3 / c ^ 2) := by
      calc 2 * ε = ε * 2 := by ring
        _ ≤ ε * (3 + 3 / c ^ 2) := by gcongr

/-- Attenuation error for the `TRRT` lobe (the geometric-series factor). -/
theorem hairAttenuation_TRRT_error {F T T' ε c : ℝ} (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hT'0 : 0 ≤ T') (hT'1 : T' ≤ 1)
    (hε : |T' - T| ≤ ε) (hc : 0 < c)
    (hDen : c ≤ 1 - F * T) (hDen' : c ≤ 1 - F * T') :
    |hairAttenuation .TRRT F T' - hairAttenuation .TRRT F T| ≤ ε * (3 + 3 / c ^ 2) := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  have hdenT : 0 < 1 - F * T := lt_of_lt_of_le hc hDen
  have hdenT' : 0 < 1 - F * T' := lt_of_lt_of_le hc hDen'
  change |(1 - F) ^ 2 * F ^ 2 * T' ^ 3 / (1 - F * T') -
    (1 - F) ^ 2 * F ^ 2 * T ^ 3 / (1 - F * T)| ≤ _
  have hfac : (1 - F) ^ 2 * F ^ 2 * T' ^ 3 / (1 - F * T') -
      (1 - F) ^ 2 * F ^ 2 * T ^ 3 / (1 - F * T)
      = (1 - F) ^ 2 * F ^ 2 *
        (T' ^ 3 / (1 - F * T') - T ^ 3 / (1 - F * T)) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg (1 - F)) (sq_nonneg F))]
  have hD : (1 - F) ^ 2 * F ^ 2 ≤ 1 := by
    have h1 : (1 - F) ^ 2 ≤ 1 := by nlinarith
    have h2 : F ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (1 - F), sq_nonneg F, h1, h2]
  have hinner : |T' ^ 3 / (1 - F * T') - T ^ 3 / (1 - F * T)|
      ≤ |T' - T| * (3 / c ^ 2) := by
    have hEq : T' ^ 3 / (1 - F * T') - T ^ 3 / (1 - F * T)
        = (T' - T) *
          (T' ^ 2 + T' * T + T ^ 2 - F * T * T' * (T' + T)) /
          ((1 - F * T') * (1 - F * T)) := by
      rw [div_sub_div (T' ^ 3) (T ^ 3) (ne_of_gt hdenT') (ne_of_gt hdenT)]
      congr 1
      ring
    set B : ℝ := T' ^ 2 + T' * T + T ^ 2 - F * T * T' * (T' + T)
    have hB : |B| ≤ 3 := by
      rw [abs_le]
      constructor
      · have hFTT : F * T * T' ≤ 1 := by
          nlinarith [mul_nonneg hF0 hT0, mul_nonneg (mul_nonneg hF0 hT0) hT'0]
        have hsum2 : T' + T ≤ 2 := by linarith
        have hsub : F * T * T' * (T' + T) ≤ 2 := by
          calc F * T * T' * (T' + T) ≤ 1 * 2 := by
                exact mul_le_mul hFTT hsum2 (by linarith) (by norm_num)
            _ = 2 := by ring
        dsimp [B]
        nlinarith [sq_nonneg T', sq_nonneg T, mul_nonneg hT'0 hT0, hsub]
      · have hsub : 0 ≤ F * T * T' * (T' + T) := by positivity
        have h1 : T' ^ 2 ≤ 1 := by nlinarith
        have h2 : T' * T ≤ 1 := by nlinarith [mul_nonneg hT'0 hT0]
        have h3 : T ^ 2 ≤ 1 := by nlinarith
        dsimp [B]
        nlinarith
    have hdenpos : 0 < (1 - F * T') * (1 - F * T) := by positivity
    rw [hEq, abs_div, abs_mul, abs_of_pos hdenpos]
    rw [div_le_iff₀ hdenpos]
    have hden : c ^ 2 ≤ (1 - F * T') * (1 - F * T) := by
      calc c ^ 2 = c * c := by ring
        _ ≤ (1 - F * T') * (1 - F * T) := by gcongr
    have hcoef3 : (3 : ℝ) ≤ (3 / c ^ 2) * ((1 - F * T') * (1 - F * T)) := by
      calc (3 : ℝ) = (3 / c ^ 2) * c ^ 2 := by field_simp
        _ ≤ (3 / c ^ 2) * ((1 - F * T') * (1 - F * T)) := by
          apply mul_le_mul_of_nonneg_left hden
          positivity
    calc
      |T' - T| * |B| ≤ |T' - T| * 3 := by gcongr
      _ ≤ |T' - T| * ((3 / c ^ 2) * ((1 - F * T') * (1 - F * T))) := by
        gcongr
      _ = |T' - T| * (3 / c ^ 2) * ((1 - F * T') * (1 - F * T)) := by ring
  have hstep1 : (1 - F) ^ 2 * F ^ 2 *
      |T' ^ 3 / (1 - F * T') - T ^ 3 / (1 - F * T)|
      ≤ |T' - T| * (3 / c ^ 2) := by
    calc (1 - F) ^ 2 * F ^ 2 *
          |T' ^ 3 / (1 - F * T') - T ^ 3 / (1 - F * T)|
        ≤ 1 * |T' ^ 3 / (1 - F * T') - T ^ 3 / (1 - F * T)| :=
          mul_le_mul_of_nonneg_right hD (abs_nonneg _)
      _ ≤ 1 * (|T' - T| * (3 / c ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ = |T' - T| * (3 / c ^ 2) := by ring
  have hstep2 : |T' - T| * (3 / c ^ 2) ≤ ε * (3 / c ^ 2) :=
    mul_le_mul_of_nonneg_right hε (by positivity)
  have hstep3 : ε * (3 / c ^ 2) ≤ ε * (3 + 3 / c ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hε0
    have : 0 ≤ 3 / c ^ 2 := by positivity
    linarith
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Uniform attenuation error over all four lobes. -/
theorem hairAttenuation_error {F T T' ε c : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hT'0 : 0 ≤ T') (hT'1 : T' ≤ 1)
    (hε : |T' - T| ≤ ε) (hc : 0 < c)
    (hDen : c ≤ 1 - F * T) (hDen' : c ≤ 1 - F * T') :
    ∀ p : Lobe, |hairAttenuation p F T' - hairAttenuation p F T| ≤
      ε * (3 + 3 / c ^ 2) := by
  intro p
  cases p with
  | R =>
      have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
      simp [hairAttenuation]
      positivity
  | TT => exact hairAttenuation_TT_error hF0 hF1 hε hc
  | TRT => exact hairAttenuation_TRT_error hF0 hF1 hT0 hT1 hT'0 hT'1 hε hc
  | TRRT => exact hairAttenuation_TRRT_error hF0 hF1 hT0 hT1 hT'0 hT'1 hε hc hDen hDen'

/-- The four-lobe response error induced by per-lobe factor errors. -/
theorem hairResponse_error {F T T' ε c β γ Mmax Nmax : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hT'0 : 0 ≤ T') (hT'1 : T' ≤ 1)
    (hε : |T' - T| ≤ ε) (hc : 0 < c)
    (hDen : c ≤ 1 - F * T) (hDen' : c ≤ 1 - F * T')
    (M M' N N' : Lobe → ℝ)
    (hβ0 : 0 ≤ β) (hγ0 : 0 ≤ γ) (hMmax0 : 0 ≤ Mmax) (hNmax0 : 0 ≤ Nmax)
    (hM : ∀ p, |M' p - M p| ≤ β) (hN : ∀ p, |N' p - N p| ≤ γ)
    (hMmax : ∀ p, |M p| ≤ Mmax) (hNmax : ∀ p, |N p| ≤ Nmax)
    (hMmax' : ∀ p, |M' p| ≤ Mmax) (hNmax' : ∀ p, |N' p| ≤ Nmax)
    (hA : ∀ p, |hairAttenuation p F T| ≤ 1) :
    |hairResponse F T' M' N' - hairResponse F T M N| ≤
      4 * ((ε * (3 + 3 / c ^ 2)) * Mmax * Nmax + β * Nmax + Mmax * γ) := by
  have hAerr := hairAttenuation_error hF0 hF1 hT0 hT1 hT'0 hT'1 hε hc hDen hDen'
  have hterm : ∀ p : Lobe,
      |hairAttenuation p F T' * M' p * N' p -
        hairAttenuation p F T * M p * N p| ≤
      (ε * (3 + 3 / c ^ 2)) * Mmax * Nmax + β * Nmax + Mmax * γ := by
    intro p
    have hα0 : 0 ≤ ε * (3 + 3 / c ^ 2) := by
      apply mul_nonneg (le_trans (abs_nonneg _) hε)
      have : 0 ≤ 3 / c ^ 2 := by positivity
      linarith
    have h := abs_mul_three_error
      (a := hairAttenuation p F T) (a' := hairAttenuation p F T')
      (m := M p) (m' := M' p) (n := N p) (n' := N' p)
      (α := ε * (3 + 3 / c ^ 2)) (β := β) (γ := γ) (A := 1) (M := Mmax) (N := Nmax)
      (hAerr p) (hM p) (hN p) (hA p) (hMmax p) (hMmax' p) (hNmax p) (hNmax' p)
      hα0 hβ0 hγ0 (by norm_num) hMmax0 hNmax0
    simpa only [one_mul] using h
  have hdiff : hairResponse F T' M' N' - hairResponse F T M N =
      ∑ i : Fin 4,
        (hairAttenuation (hairLobeOf i) F T' * M' (hairLobeOf i) * N' (hairLobeOf i) -
          hairAttenuation (hairLobeOf i) F T * M (hairLobeOf i) * N (hairLobeOf i)) := by
    simp [hairResponse, Finset.sum_sub_distrib]
  rw [hdiff]
  calc
    |∑ i : Fin 4, (hairAttenuation (hairLobeOf i) F T' * M' (hairLobeOf i) *
        N' (hairLobeOf i) -
        hairAttenuation (hairLobeOf i) F T * M (hairLobeOf i) * N (hairLobeOf i))|
        ≤ ∑ i : Fin 4, |hairAttenuation (hairLobeOf i) F T' * M' (hairLobeOf i) *
            N' (hairLobeOf i) -
            hairAttenuation (hairLobeOf i) F T * M (hairLobeOf i) * N (hairLobeOf i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4,
        ((ε * (3 + 3 / c ^ 2)) * Mmax * Nmax + β * Nmax + Mmax * γ) := by
      apply Finset.sum_le_sum
      intro i _
      exact hterm (hairLobeOf i)
    _ = 4 * ((ε * (3 + 3 / c ^ 2)) * Mmax * Nmax + β * Nmax + Mmax * γ) := by
      simp [Finset.sum_const, Finset.card_univ]
      ring

/-- The complete hair closure response is the indexed four-lobe response with
the per-channel tint folded into the longitudinal factor. -/
theorem hairClosure_response_eq (q : HairSample) (i : Fin 3) :
    (hairClosure q).response q i =
      hairResponse (hairSampleF q) (hairSampleT q i)
        (fun p => q.tint p i * hairSampleM q p) (hairSampleN q) := by
  unfold hairClosure hairResponse hairLobeResponse
  simp only [lobes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_four]
  simp [hairLobeOf]
  ring

end HairSpec
