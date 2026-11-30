import HairSpec.I0LaplaceSharp
import Mathlib

/-!
# Sharp Gaussian-type bounds for the Laplace integral of log-I0

For `z ≥ 16` the Laplace integral
`J(z) = sqrt(z/(2π)) ∫_{-π}^{π} exp(-z(1-cos θ)) dθ`
satisfies `99/100 ≤ J(z) ≤ 21/20`, hence
`|log I0(z) - (z - log(2πz)/2)| ≤ 1/20`. No axioms, no `sorry`.
-/

namespace HairSpec

open Real MeasureTheory Filter

/-! ## Cosine comparison lemmas -/

theorem cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have ht0 : 0 ≤ x / 2 := by linarith
  have hsq1 : (x / 2) ^ 2 ≤ 1 := by nlinarith
  have ha0 : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by nlinarith
  have hsin : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) := Real.sin_ge_sub_cube ht0
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ ha0 hsin 2
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    linarith
  have hkey : 2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2
      = x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 1152 := by ring
  have hx6 : 0 ≤ x ^ 6 / 1152 := by positivity
  nlinarith [hsq, hcos, hkey, hx6]

theorem one_sub_cos_ge_mul_sq {x : ℝ} (hx : |x| ≤ 1) :
    (11 : ℝ) / 24 * x ^ 2 ≤ 1 - Real.cos x := by
  have hx2' : |x| ≤ 2 := by linarith
  have habs2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have habs4 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow x 4, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)]
  have hcosx : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    have h := cos_le_one_sub_sq_div_two_add_pow_four (abs_nonneg x) hx2'
    rw [Real.cos_abs] at h
    rw [habs2, habs4] at h
    exact h
  have hx2 : x ^ 2 ≤ 1 := by
    have h := abs_le.1 hx; nlinarith [h.1, h.2]
  have hx4 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x, hx2]
  have h1 : 1 - Real.cos x ≥ x ^ 2 / 2 - x ^ 4 / 24 := by linarith [hcosx]
  have h2 : x ^ 2 / 2 - x ^ 4 / 24 ≥ (11 : ℝ) / 24 * x ^ 2 := by nlinarith [hx4]
  linarith [h1, h2]

theorem one_sub_cos_one_ge : (11 : ℝ) / 24 ≤ 1 - Real.cos 1 := by
  have h := one_sub_cos_ge_mul_sq (x := 1) (by norm_num)
  norm_num at h ⊢
  exact h

theorem one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

/-! ## Definition of J and the log-I0 identity -/

noncomputable def hairI0LaplaceJ (z : ℝ) : ℝ :=
  Real.sqrt (z / (2 * π)) * ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ))

theorem hairI0LaplaceJ_pos {z : ℝ} (hz : 0 < z) : 0 < hairI0LaplaceJ z := by
  have hsqrt : 0 < Real.sqrt (z / (2 * π)) := by positivity
  have hint : 0 < ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) := by
    apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (by fun_prop : ContinuousOn (fun θ : ℝ => Real.exp (-z * (1 - Real.cos θ))) (Set.Icc (-π) π))
      (fun θ _ => (Real.exp_pos _).le)
      ⟨0, by constructor <;> linarith [Real.pi_pos], Real.exp_pos _⟩
  exact mul_pos hsqrt hint

theorem log_hairBesselI0_eq_logJ {z : ℝ} (hz : 0 < z) :
    Real.log (hairBesselI0 z) = z - Real.log (2 * π * z) / 2 + Real.log (hairI0LaplaceJ z) := by
  have hrep := integral_exp_cos_eq z
  have hsplit : ∫ θ in (-π)..π, Real.exp (z * Real.cos θ) =
      Real.exp z * ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) := by
    have hpoint : ∀ θ, Real.exp (z * Real.cos θ) = Real.exp z * Real.exp (-z * (1 - Real.cos θ)) := by
      intro θ
      have hexp : z * Real.cos θ = z + (-z * (1 - Real.cos θ)) := by ring
      rw [hexp, Real.exp_add]
    rw [intervalIntegral.integral_congr (fun θ _ => hpoint θ)]
    rw [intervalIntegral.integral_const_mul]
  have hmulpos : 0 < Real.sqrt (z / (2 * π)) := by positivity
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) := rfl
  have h2piI0 : 2 * π * hairBesselI0 z =
      Real.exp z * (hairI0LaplaceJ z / Real.sqrt (z / (2 * π))) := by
    rw [← hrep]
    rw [hsplit]
    rw [hJdef]
    field_simp [hmulpos.ne']
  have hI0pos : 0 < hairBesselI0 z := hairBesselI0_pos z
  have hI0ne : hairBesselI0 z ≠ 0 := hI0pos.ne'
  have hlog2piI0 : Real.log (2 * π * hairBesselI0 z) =
      z + Real.log (hairI0LaplaceJ z) - Real.log (Real.sqrt (z / (2 * π))) := by
    rw [h2piI0]
    rw [Real.log_mul (Real.exp_pos z).ne' (ne_of_gt (div_pos (hairI0LaplaceJ_pos hz) (Real.sqrt_pos.2 (by positivity : 0 < z/(2*π)))))]
    rw [Real.log_exp]
    rw [Real.log_div (hairI0LaplaceJ_pos hz).ne' (by positivity : Real.sqrt (z/(2*π)) ≠ 0)]
    ring
  have hlog2pi : Real.log (2 * π * hairBesselI0 z) = Real.log (2 * π) + Real.log (hairBesselI0 z) := by
    rw [Real.log_mul (by positivity : (2:ℝ)*π ≠ 0) hI0ne]
  rw [hlog2pi] at hlog2piI0
  have hlogsqrt : Real.log (Real.sqrt (z / (2 * π))) = Real.log (2 * π * z) / 2 - Real.log (2 * π) := by
    rw [Real.log_sqrt (by positivity : 0 ≤ z/(2*π))]
    rw [Real.log_div (by positivity : z ≠ 0) (by positivity : (2:ℝ)*π ≠ 0)]
    have hmul : Real.log (2 * π * z) = Real.log (2 * π) + Real.log z := by
      rw [Real.log_mul (by positivity : (2:ℝ)*π ≠ 0) (by positivity : z ≠ 0)]
    linarith [hmul]
  linarith [hlog2piI0, hlogsqrt, hlog2pi]

/-! ## Lower bound: J ≥ 99/100 -/

theorem hairI0LaplaceJ_lower {z : ℝ} (hz : 16 ≤ z) :
    (99 : ℝ) / 100 ≤ hairI0LaplaceJ z := by
  have hzpos : 0 < z := by linarith
  set b := z / 2 with hb
  have hbpos : 0 < b := by linarith
  -- 1 - cos θ ≤ θ²/2, so ∫ exp(-z(1-cosθ)) ≥ ∫ exp(-b θ²)
  have hlowerint : ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) ≥
      ∫ θ in (-π)..π, Real.exp (-b * θ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (μ := volume)
    · exact (by fun_prop : Continuous (fun θ => Real.exp (-b * θ ^ 2))).intervalIntegrable (-π) π
    · exact (by fun_prop : Continuous (fun θ => Real.exp (-z * (1 - Real.cos θ)))).intervalIntegrable (-π) π
    · intro θ hθ
      have hqc : 1 - Real.cos θ ≤ θ ^ 2 / 2 := one_sub_cos_le_sq_div_two θ
      have h1 : z * (1 - Real.cos θ) ≤ b * θ ^ 2 := by
        have h2 : z * (1 - Real.cos θ) ≤ z * (θ ^ 2 / 2) := by nlinarith [hzpos, hqc]
        have h3 : z * (θ ^ 2 / 2) = b * θ ^ 2 := by rw [hb]; ring
        linarith [h2, h3]
      have hle : -b * θ ^ 2 ≤ -z * (1 - Real.cos θ) := by linarith [h1]
      exact Real.exp_le_exp.2 hle
  -- Gaussian on [-π,π]: ∫ exp(-b θ²) ≥ √(π/b) - (1/(bπ)) exp(-bπ²)
  have heven : ∫ θ in (-π)..π, Real.exp (-b * θ ^ 2) =
      2 * ∫ θ in (0:ℝ)..π, Real.exp (-b * θ ^ 2) := by
    have hleft : ∫ θ in (-π)..(0:ℝ), Real.exp (-b * θ ^ 2) =
        ∫ θ in (0:ℝ)..π, Real.exp (-b * θ ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_neg (fun x => Real.exp (-b * x ^ 2)) (a := (-π : ℝ)) (b := (0 : ℝ))
      have heq : (fun x : ℝ => Real.exp (-b * (-x) ^ 2)) = (fun x : ℝ => Real.exp (-b * x ^ 2)) := by
        funext x; simp [sq]
      rw [heq] at hcomp
      simpa [neg_zero, neg_neg] using hcomp
    rw [← intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous (fun θ => Real.exp (-b * θ ^ 2))).intervalIntegrable (-π) 0)
          ((by fun_prop : Continuous (fun θ => Real.exp (-b * θ ^ 2))).intervalIntegrable 0 π)]
    linarith [hleft]
  have hioi := intervalIntegral.integral_Ioi_sub_Ioi
    ((integrable_exp_neg_mul_sq hbpos).integrableOn) (by linarith [Real.pi_pos] : (0:ℝ) ≤ π)
  have hioi0 : ∫ θ in Set.Ioi (0:ℝ), Real.exp (-b * θ ^ 2) = Real.sqrt (π / b) / 2 :=
    integral_gaussian_Ioi b
  -- tail bound via linear comparison
  have htail : ∫ θ in Set.Ioi π, Real.exp (-b * θ ^ 2) ≤
      (1 / (b * π)) * Real.exp (-b * π ^ 2) := by
    have hmono : ∫ θ in Set.Ioi π, Real.exp (-b * θ ^ 2) ≤
        ∫ θ in Set.Ioi π, Real.exp (-(b * π) * θ) := by
      apply setIntegral_mono_on
      · exact (integrable_exp_neg_mul_sq hbpos).integrableOn
      · exact exp_neg_integrableOn_Ioi π (by positivity : 0 < b * π)
      · exact measurableSet_Ioi
      · intro θ hθ
        have hθπ : π ≤ θ := le_of_lt hθ
        have hle : -b * θ ^ 2 ≤ -(b * π) * θ := by
          have hsq : π * θ ≤ θ ^ 2 := by
            have h1 : 0 ≤ θ := by linarith [hθπ, Real.pi_pos]
            have h2 : 0 ≤ θ - π := by linarith [hθπ]
            have h3 : 0 ≤ θ * (θ - π) := mul_nonneg h1 h2
            linarith [h3]
          nlinarith [hbpos, hsq]
        exact Real.exp_le_exp.2 hle
    have hval : ∫ θ in Set.Ioi π, Real.exp (-(b * π) * θ) =
        (1 / (b * π)) * Real.exp (-b * π ^ 2) := by
      have heq_integrand : Set.EqOn (fun θ => Real.exp (-(b * π) * θ)) (fun θ => Real.exp (-(b * π * θ))) (Set.Ioi π) :=
        fun θ _ => by
          show Real.exp (-(b * π) * θ) = Real.exp (-(b * π * θ))
          rw [show -(b * π) * θ = -(b * π * θ) by ring]
      have hintegrand : ∫ θ in Set.Ioi π, Real.exp (-(b * π) * θ) = ∫ θ in Set.Ioi π, Real.exp (-(b * π * θ)) :=
        setIntegral_congr_fun measurableSet_Ioi heq_integrand
      have hcomp := integral_comp_mul_left_Ioi (g := fun u => Real.exp (-u)) (a := π) (b := b * π)
        (by positivity : 0 < b * π)
      have hexp : ∫ u in Set.Ioi (b * π * π), Real.exp (-u) = Real.exp (-(b * π * π)) :=
        integral_exp_neg_Ioi (b * π * π)
      rw [hintegrand, hcomp, hexp]
      simp [smul_eq_mul]
      have hpi : (b * π * π : ℝ) = b * π ^ 2 := by ring
      rw [hpi]
      simp
    exact hmono.trans (le_of_eq hval)
  have hgauss : ∫ θ in (-π)..π, Real.exp (-b * θ ^ 2) ≥
      Real.sqrt (π / b) - (2 / (b * π)) * Real.exp (-b * π ^ 2) := by
    rw [heven]
    rw [← hioi]
    rw [hioi0]
    have htail2 : 2 * ∫ θ in Set.Ioi π, Real.exp (-b * θ ^ 2) ≤ (2 / (b * π)) * Real.exp (-b * π ^ 2) := by
      have h := mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 2)
      have hsimp : 2 * (1 / (b * π)) * Real.exp (-b * π ^ 2) = (2 / (b * π)) * Real.exp (-b * π ^ 2) := by ring
      linarith [h, hsimp]
    linarith [htail2]
  -- sqrt(z/(2π)) * sqrt(π/b) = 1
  have hsqrtmul : Real.sqrt (z / (2 * π)) * Real.sqrt (π / b) = 1 := by
    rw [hb]
    have hexpr : (z / (2 * π)) * (π / (z / 2)) = 1 := by field_simp [hzpos.ne', Real.pi_pos.ne']
    rw [← Real.sqrt_mul (by positivity : 0 ≤ z/(2*π)) (π/b)]
    rw [hexpr]
    rw [Real.sqrt_one]
  -- tail small
  have htailsmall : Real.sqrt (z / (2 * π)) * (1 / (b * π)) * Real.exp (-b * π ^ 2) ≤ 1 / 200 := by
    -- First show sqrt(z/(2π))*(1/(bπ)) = 2/(π*sqrt(2πz)) ≤ 1/10
    have hsqrt : Real.sqrt (z / (2 * π)) * (1 / (b * π)) ≤ 1 / 10 := by
      have hb' : b = z / 2 := hb
      rw [hb']
      field_simp [hzpos.ne']
      have ha : 0 ≤ 2 * Real.sqrt (z / (2 * π)) * 10 := by positivity
      have hb0 : 0 ≤ z * π := by positivity
      have hsq : (2 * Real.sqrt (z / (2 * π)) * 10) ^ 2 ≤ (z * π) ^ 2 := by
        have h1 : (2 * Real.sqrt (z / (2 * π)) * 10) ^ 2 = 400 * z / (2 * π) := by
          have hsq : 0 ≤ z / (2 * π) := by (have : 0 < 2 * π := mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos; exact le_of_lt (div_pos hzpos this))
          calc (2 * Real.sqrt (z / (2 * π)) * 10) ^ 2
              = (2 * Real.sqrt (z / (2 * π))) ^ 2 * 10 ^ 2 := by simp [mul_pow]
            _ = (4 * (Real.sqrt (z / (2 * π))) ^ 2) * 100 := by ring
            _ = 4 * (z / (2 * π)) * 100 := by simp [Real.sq_sqrt (by (have : 0 < 2 * π := mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos; exact le_of_lt (div_pos hzpos this)))]
            _ = 400 * z / (2 * π) := by ring
        rw [h1]
        have h2 : 400 * z / (2 * π) ≤ (z * π) ^ 2 := by
          have hπ3 : (27 : ℝ) ≤ π ^ 3 := by
            have hπ : (3 : ℝ) ≤ π := le_of_lt Real.pi_gt_three
            nlinarith [hπ, mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt Real.pi_pos)]
          have hz16 : (16 : ℝ) ≤ z := hz
          have hprod : (27 : ℝ) * 16 ≤ π ^ 3 * z := mul_le_mul hπ3 hz16 (by norm_num) (le_of_lt (pow_pos Real.pi_pos 3))
          have h200 : (200 : ℝ) ≤ π ^ 3 * z := by nlinarith [hprod]
          have h400 : 400 * z ≤ 2 * z ^ 2 * π ^ 3 := by
            have h := mul_le_mul_of_nonneg_left h200 (by positivity : 0 ≤ 2 * z)
            nlinarith [h]
          have hpos : 0 < 2 * π := by positivity
          have heq : 2 * z ^ 2 * π ^ 3 = (z * π) ^ 2 * (2 * π) := by ring
          exact (div_le_iff₀ hpos).mpr (h400.trans (le_of_eq heq))
        exact h2
      exact (sq_le_sq (a := 2 * Real.sqrt (z / (2 * π)) * 10) (b := z * π)).mp hsq |> (fun h => by rwa [abs_of_nonneg ha, abs_of_nonneg hb0] at h)
    have hexp : Real.exp (-b * π ^ 2) ≤ 1 / 20 := by
      have hge20 : (20 : ℝ) ≤ Real.exp (b * π ^ 2) := by
        have h1 : b * π ^ 2 + 1 ≤ Real.exp (b * π ^ 2) := Real.add_one_le_exp (b * π ^ 2)
        have h2 : (20 : ℝ) ≤ b * π ^ 2 + 1 := by
          have hb' : b = z / 2 := hb
          rw [hb']
          nlinarith [hz, Real.pi_gt_three, sq_nonneg π]
        exact le_trans h2 h1
      rw [show -b * π ^ 2 = -(b * π ^ 2) by ring]
      rw [Real.exp_neg (b * π ^ 2)]
      simpa [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 20)).mpr hge20
    have hnonneg1 : 0 ≤ Real.sqrt (z / (2 * π)) * (1 / (b * π)) := by positivity
    have hnonneg2 : 0 ≤ Real.exp (-b * π ^ 2) := Real.exp_pos _ |>.le
    have := mul_le_mul hsqrt hexp hnonneg2 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    exact this.trans (le_of_eq (by norm_num : ((1 : ℝ) / 10) * (1 / 20) = 1 / 200))
  -- assemble
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) := rfl
  have h1 : Real.sqrt (z / (2 * π)) * ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) ≥
      1 - Real.sqrt (z / (2 * π)) * (2 / (b * π)) * Real.exp (-b * π ^ 2) := by
    have ha : Real.sqrt (z / (2 * π)) * ∫ θ in (-π)..π, Real.exp (-z * (1 - Real.cos θ)) ≥
        Real.sqrt (z / (2 * π)) * ∫ θ in (-π)..π, Real.exp (-b * θ ^ 2) := by
      exact mul_le_mul_of_nonneg_left hlowerint (Real.sqrt_nonneg _)
    have hb : Real.sqrt (z / (2 * π)) * ∫ θ in (-π)..π, Real.exp (-b * θ ^ 2) ≥
        Real.sqrt (z / (2 * π)) * (Real.sqrt (π / b) - (2 / (b * π)) * Real.exp (-b * π ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hgauss (Real.sqrt_nonneg _)
    have hc : Real.sqrt (z / (2 * π)) * (Real.sqrt (π / b) - (2 / (b * π)) * Real.exp (-b * π ^ 2)) =
        1 - Real.sqrt (z / (2 * π)) * (2 / (b * π)) * Real.exp (-b * π ^ 2) := by
      rw [mul_sub, hsqrtmul]
      ring
    nlinarith [ha, hb, hc]
  have h2 : 1 - Real.sqrt (z / (2 * π)) * (2 / (b * π)) * Real.exp (-b * π ^ 2) ≥ 99 / 100 := by
    have htail2 : Real.sqrt (z / (2 * π)) * (2 / (b * π)) * Real.exp (-b * π ^ 2) ≤ 1 / 100 := by
      have h := mul_le_mul_of_nonneg_right htailsmall (by norm_num : (0:ℝ) ≤ 2)
      have heq : Real.sqrt (z / (2 * π)) * (1 / (b * π)) * Real.exp (-b * π ^ 2) * 2 = Real.sqrt (z / (2 * π)) * (2 / (b * π)) * Real.exp (-b * π ^ 2) := by ring
      rw [heq] at h
      exact h.trans (le_of_eq (by norm_num : (1 : ℝ) / 200 * 2 = 1 / 100))
    linarith [htail2]
  have hfinal : (99 : ℝ) / 100 ≤ hairI0LaplaceJ z := by
    rw [hJdef]
    linarith [h1, h2]
  exact hfinal
/-! ## Upper bound: J ≤ 21/20 -/

theorem hairI0LaplaceJ_upper {z : ℝ} (hz : 16 ≤ z) :
    hairI0LaplaceJ z ≤ (21 : ℝ) / 20 := by
  have hzpos : 0 < z := by linarith
  set c := (11 : ℝ) / 24 with hc
  have hcpos : 0 < c := by rw [hc]; norm_num
  have hc16 : (1 : ℝ) / 16 ≤ c := by rw [hc]; norm_num
  have hJdef : hairI0LaplaceJ z = Real.sqrt (z / (2 * π)) *
      ∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x)) := rfl
  have hcont : Continuous (fun x : ℝ => Real.exp (-z * (1 - Real.cos x))) := by fun_prop
  -- split the integral at -1 and 1
  have hsplit : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) =
      (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x))) +
      (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) +
      (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-π) (-1)) (hcont.intervalIntegrable (-1) 1)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-π) 1) (hcont.intervalIntegrable 1 π)
    have H1 : (∫ x in (-π)..1, Real.exp (-z * (1 - Real.cos x))) =
        (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x))) +
        (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) := h1.symm
    have H2 : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) =
        (∫ x in (-π)..1, Real.exp (-z * (1 - Real.cos x))) +
        (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := h2.symm
    rw [H2, H1]
  -- evenness: ∫_{-π}^{-1} = ∫_{1}^{π}
  have hleft : (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x))) =
      (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := by
    have hcomp : (∫ x in 1..π, Real.exp (-z * (1 - Real.cos (-x)))) =
        ∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x)) :=
      intervalIntegral.integral_comp_neg (fun x => Real.exp (-z * (1 - Real.cos x)))
        (a := (1 : ℝ)) (b := π)
    have heven : (∫ x in 1..π, Real.exp (-z * (1 - Real.cos (-x)))) =
        (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp [Real.cos_neg]
    calc (∫ x in (-π)..(-1), Real.exp (-z * (1 - Real.cos x)))
        = (∫ x in 1..π, Real.exp (-z * (1 - Real.cos (-x)))) := hcomp.symm
      _ = (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) := heven
  -- middle: ∫_{-1}^{1} F ≤ √(π/(c z))
  have hmid : (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) ≤
      Real.sqrt (π / (c * z)) := by
    have hpoint : ∀ x ∈ Set.Icc (-1) 1,
        Real.exp (-z * (1 - Real.cos x)) ≤ Real.exp (-(c * z) * x ^ 2) := by
      intro x hx
      have hqc : c * x ^ 2 ≤ 1 - Real.cos x := by
        have h := one_sub_cos_ge_mul_sq (x := x) (abs_le.2 hx)
        simpa [hc] using h
      have hle : -z * (1 - Real.cos x) ≤ -(c * z) * x ^ 2 := by
        nlinarith [hzpos, hqc]
      exact Real.exp_le_exp.2 hle
    have hmono : (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) ≤
        (∫ x in (-1)..1, Real.exp (-(c * z) * x ^ 2)) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      · exact hcont.intervalIntegrable (-1) 1
      · exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(c * z) * x ^ 2))).intervalIntegrable (-1) 1
      · intro x hx
        exact hpoint x hx
    have hgauss : (∫ x in (-1)..1, Real.exp (-(c * z) * x ^ 2)) ≤ Real.sqrt (π / (c * z)) := by
      calc (∫ x in (-1)..1, Real.exp (-(c * z) * x ^ 2))
          = ∫ x in Set.Ioc (-1) 1, Real.exp (-(c * z) * x ^ 2) :=
            intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)
        _ ≤ ∫ x, Real.exp (-(c * z) * x ^ 2) := by
            apply setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity : 0 < c * z))
            filter_upwards with x
            exact (Real.exp_pos _).le
        _ = Real.sqrt (π / (c * z)) := integral_gaussian (c * z)
    exact hmono.trans hgauss
  -- right: ∫_{1}^{π} F ≤ (π-1) exp(-cz)
  have hright : (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) ≤
      (π - 1) * Real.exp (-(c * z)) := by
    have hpoint : ∀ x ∈ Set.Icc 1 π, Real.exp (-z * (1 - Real.cos x)) ≤ Real.exp (-(c * z)) := by
      intro x hx
      have hcos : Real.cos x ≤ Real.cos 1 :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1) hx.2 hx.1
      have hqc : c ≤ 1 - Real.cos x := by
        rw [hc]
        linarith [hcos, one_sub_cos_one_ge]
      have hle : -z * (1 - Real.cos x) ≤ -(c * z) := by nlinarith [hzpos, hqc]
      exact Real.exp_le_exp.2 hle
    have hmono : (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) ≤
        (∫ x in 1..π, Real.exp (-(c * z))) := by
      apply intervalIntegral.integral_mono_on (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π)
      · exact hcont.intervalIntegrable 1 π
      · exact intervalIntegrable_const
      · intro x hx
        exact hpoint x hx
    have hval : (∫ x in 1..π, Real.exp (-(c * z))) = (π - 1) * Real.exp (-(c * z)) := by
      rw [intervalIntegral.integral_const]
      simp
    exact hmono.trans (le_of_eq hval)
  -- assemble the three pieces
  have hintbound : (∫ x in (-π)..π, Real.exp (-z * (1 - Real.cos x))) ≤
      Real.sqrt (π / (c * z)) + 2 * ((π - 1) * Real.exp (-(c * z))) := by
    rw [hsplit, hleft]
    calc (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x))) +
          (∫ x in (-1)..1, Real.exp (-z * (1 - Real.cos x))) +
          (∫ x in 1..π, Real.exp (-z * (1 - Real.cos x)))
        ≤ ((π - 1) * Real.exp (-(c * z))) + Real.sqrt (π / (c * z)) +
          ((π - 1) * Real.exp (-(c * z))) := by
          linarith [hmid, hright]
      _ = Real.sqrt (π / (c * z)) + 2 * ((π - 1) * Real.exp (-(c * z))) := by ring
  have hJbound : hairI0LaplaceJ z ≤
      Real.sqrt (z / (2 * π)) *
        (Real.sqrt (π / (c * z)) + 2 * ((π - 1) * Real.exp (-(c * z)))) := by
    rw [hJdef]
    exact mul_le_mul_of_nonneg_left hintbound (Real.sqrt_nonneg _)
  -- √(z/(2π)) √(π/(cz)) = √(12/11)
  have hterm1 : Real.sqrt (z / (2 * π)) * Real.sqrt (π / (c * z)) = Real.sqrt (12 / 11) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ z / (2 * π)) (π / (c * z))]
    have hprod : (z / (2 * π)) * (π / (c * z)) = 12 / 11 := by
      rw [hc]
      field_simp
      ring
    rw [hprod]
  -- tail: 2(π-1) √(z/(2π)) e^{-cz} ≤ 1/200
  have htailbound :
      Real.sqrt (z / (2 * π)) * (2 * ((π - 1) * Real.exp (-(c * z)))) ≤ 1 / 200 := by
    have hfactor : Real.sqrt (z / (2 * π)) * Real.exp (-(c * z)) ≤
        Real.sqrt (16 / (2 * π)) * Real.exp (-(22 / 3 : ℝ)) := by
      set w := z - 16 with hw
      have hw0 : 0 ≤ w := by linarith
      have hz16 : z = 16 + w := by linarith
      have hsq : Real.sqrt (z / (2 * π)) =
          Real.sqrt (16 / (2 * π)) * Real.sqrt (1 + w / 16) := by
        rw [hz16]
        have hprod : (16 + w) / (2 * π) = (16 / (2 * π)) * (1 + w / 16) := by
          field_simp
        rw [hprod, Real.sqrt_mul (by positivity : 0 ≤ 16 / (2 * π))]
      have hexp : Real.exp (-(c * z)) =
          Real.exp (-(22 / 3 : ℝ)) * Real.exp (-(c * w)) := by
        rw [hz16]
        have hc16' : c * 16 = 22 / 3 := by rw [hc]; norm_num
        have hsum : -(c * (16 + w)) = -(22 / 3 : ℝ) + -(c * w) := by linarith
        rw [hsum, Real.exp_add]
      rw [hsq, hexp]
      have hle : Real.sqrt (1 + w / 16) * Real.exp (-(c * w)) ≤ 1 := by
        have hc' : 0 < c := by linarith
        have hsq1 : Real.sqrt (1 + w / 16) ≤ 1 + w / 16 := by
          apply Real.sqrt_le_iff.2
          constructor
          · linarith
          · nlinarith
        have hexp1 : Real.exp (-(c * w)) ≤ 1 / (1 + c * w) := by
          rw [Real.exp_neg, one_div]
          have hpos : 0 < Real.exp (c * w) := Real.exp_pos _
          have hpos2 : 0 < 1 + c * w := by positivity
          have hle1 : 1 + c * w ≤ Real.exp (c * w) := by
            linarith [Real.add_one_le_exp (c * w)]
          exact (inv_le_inv₀ hpos hpos2).mpr hle1
        have hcw : 1 + w / 16 ≤ 1 + c * w := by nlinarith
        have hfrac : (1 + w / 16) * (1 / (1 + c * w)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          exact hcw
        calc Real.sqrt (1 + w / 16) * Real.exp (-(c * w))
            ≤ (1 + w / 16) * (1 / (1 + c * w)) := by
              apply mul_le_mul hsq1 hexp1 (Real.exp_pos _).le (by positivity)
          _ ≤ 1 := hfrac
      have hstep : Real.sqrt (16 / (2 * π)) * Real.sqrt (1 + w / 16) *
            (Real.exp (-(22 / 3 : ℝ)) * Real.exp (-(c * w))) =
          Real.sqrt (16 / (2 * π)) * Real.exp (-(22 / 3 : ℝ)) *
            (Real.sqrt (1 + w / 16) * Real.exp (-(c * w))) := by ring
      rw [hstep]
      have hnn : 0 ≤ Real.sqrt (16 / (2 * π)) * Real.exp (-(22 / 3 : ℝ)) := by positivity
      calc Real.sqrt (16 / (2 * π)) * Real.exp (-(22 / 3 : ℝ)) *
            (Real.sqrt (1 + w / 16) * Real.exp (-(c * w)))
          ≤ Real.sqrt (16 / (2 * π)) * Real.exp (-(22 / 3 : ℝ)) * 1 := by
            exact mul_le_mul_of_nonneg_left hle hnn
        _ = Real.sqrt (16 / (2 * π)) * Real.exp (-(22 / 3 : ℝ)) := by ring
    have hsqrt16 : Real.sqrt (16 / (2 * π)) ≤ 8 / 5 := by
      apply Real.sqrt_le_iff.2
      constructor
      · norm_num
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [Real.pi_gt_d2]
    have hexp22 : Real.exp (-(22 / 3 : ℝ)) ≤ 1 / 1400 := by
      have he7 : (1096 : ℝ) ≤ Real.exp 7 := by
        have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
          rw [← Real.exp_nat_mul 1 7]
          norm_num
        rw [h7]
        have hb : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
        have hpow : (1096 : ℝ) ≤ (2.7182818283 : ℝ) ^ 7 := by norm_num
        exact hpow.trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) hb 7)
      have he13 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
        have h := Real.add_one_le_exp (1 / 3 : ℝ)
        linarith
      have hprod : Real.exp (22 / 3 : ℝ) = Real.exp 7 * Real.exp (1 / 3) := by
        rw [← Real.exp_add]
        norm_num
      have hge : (1400 : ℝ) ≤ Real.exp (22 / 3 : ℝ) := by
        rw [hprod]
        have hnum : (1096 : ℝ) * (4 / 3) ≥ 1400 := by norm_num
        exact hnum.trans (mul_le_mul he7 he13 (by norm_num) (by positivity))
      rw [Real.exp_neg]
      have hle : (Real.exp (22 / 3 : ℝ))⁻¹ ≤ (1400 : ℝ)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by norm_num)).mpr hge
      simpa [one_div] using hle
    have hpi : 2 * (π - 1) ≤ (43 : ℝ) / 10 := by
      have hπ : π < 3.15 := Real.pi_lt_d2
      nlinarith
    calc Real.sqrt (z / (2 * π)) * (2 * ((π - 1) * Real.exp (-(c * z))))
        = (Real.sqrt (z / (2 * π)) * Real.exp (-(c * z))) * (2 * (π - 1)) := by ring
      _ ≤ (Real.sqrt (16 / (2 * π)) * Real.exp (-(22 / 3 : ℝ))) * (2 * (π - 1)) := by
          apply mul_le_mul_of_nonneg_right hfactor
          nlinarith [Real.pi_gt_three]
      _ ≤ ((8 / 5) * (1 / 1400)) * (43 / 10) := by
          apply mul_le_mul
          · exact mul_le_mul hsqrt16 hexp22 (Real.exp_pos _).le (by positivity)
          · exact hpi
          · nlinarith [Real.pi_gt_three]
          · positivity
      _ ≤ 1 / 200 := by norm_num
  have hsqrt1211 : Real.sqrt (12 / 11 : ℝ) ≤ 21 / 20 - 1 / 200 := by
    apply Real.sqrt_le_iff.2
    constructor <;> norm_num
  calc hairI0LaplaceJ z
      ≤ Real.sqrt (z / (2 * π)) *
          (Real.sqrt (π / (c * z)) + 2 * ((π - 1) * Real.exp (-(c * z)))) := hJbound
    _ = Real.sqrt (12 / 11) +
          Real.sqrt (z / (2 * π)) * (2 * ((π - 1) * Real.exp (-(c * z)))) := by
        rw [mul_add, hterm1]
    _ ≤ (21 / 20 - 1 / 200) + 1 / 200 := by
        linarith [hsqrt1211, htailbound]
    _ = 21 / 20 := by norm_num

/-! ## The final two-sided residual -/

theorem log_hairBesselI0_residual_gaussian {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| ≤ (1 : ℝ) / 20 := by
  have hzpos : 0 < z := by linarith
  have hlogJ := log_hairBesselI0_eq_logJ hzpos
  have hlow := hairI0LaplaceJ_lower hz
  have hupp := hairI0LaplaceJ_upper hz
  have hJpos := hairI0LaplaceJ_pos hzpos
  have hloglow : -(1 : ℝ) / 20 ≤ Real.log (hairI0LaplaceJ z) := by
    have hlog : Real.log (99 / 100) ≤ Real.log (hairI0LaplaceJ z) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 99 / 100) hlow
    have hbound : -(1 / 20 : ℝ) ≤ Real.log (99 / 100) := by
      have he : Real.exp (-(1 / 20 : ℝ)) ≤ 99 / 100 := by
        have he1 : Real.exp (1 / 20 : ℝ) ≥ 100 / 99 := by
          have hadd := Real.add_one_le_exp (1 / 20 : ℝ)
          linarith
        have hpos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
        have : (Real.exp (1 / 20 : ℝ))⁻¹ ≤ (100 / 99 : ℝ)⁻¹ :=
          (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 100 / 99)).mpr he1
        rw [show -(1 / 20 : ℝ) = -(1 / 20) by rfl, Real.exp_neg]
        simpa [one_div] using this
      exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 99 / 100)).2 he
    linarith [hlog, hbound]
  have hlogupp : Real.log (hairI0LaplaceJ z) ≤ (1 : ℝ) / 20 := by
    have hlog : Real.log (hairI0LaplaceJ z) ≤ Real.log (21 / 20) :=
      Real.log_le_log hJpos hupp
    have hbound : Real.log (21 / 20) ≤ (1 : ℝ) / 20 := by
      have he : (21 : ℝ) / 20 ≤ Real.exp (1 / 20 : ℝ) := by
        have hadd := Real.add_one_le_exp (1 / 20 : ℝ)
        norm_num at hadd ⊢
        linarith
      exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 21 / 20)).2 he
    linarith [hlog, hbound]
  have habs : |Real.log (hairI0LaplaceJ z)| ≤ (1 : ℝ) / 20 := by
    rw [abs_le]
    constructor <;> linarith [hloglow, hlogupp]
  have hfinal : |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2)| =
      |Real.log (hairI0LaplaceJ z)| := by
    rw [hlogJ]
    ring_nf
  rw [hfinal]
  exact habs

end HairSpec
