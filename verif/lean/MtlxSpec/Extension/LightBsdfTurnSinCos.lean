import MtlxSpec.VerifiedQuadrant
import MtlxSpec.VerifiedPolynomial
import MtlxSpec.VerifiedReduction

/-! EXT-SUPPORT: EXT-003 — sine and cosine of a full turn, `sin(2π u)` and `cos(2π u)` for
`u ∈ [0, 1]`, as the walk's direction sampler needs them.

The generic `VerifiedTrig.sincos` reduces an arbitrary angle with a 256-bit Payne–Hanek
product, which costs about 20 times libm. For an azimuth `2π u` the reduction is exact:
`q` is the nearest integer to `4u`, `x = 4u - q` has `|x| ≤ 1/2`, and the angle is
`(π/2)(x + q)`. The same rounded polynomial kernels and quadrant reconstruction as
`VerifiedTrig.sincos` then give the same absolute bound, `2^-20`. -/
namespace MtlxSpec.LightBsdf.Turn
open MtlxSpec.VerifiedTrig Binary32 Real

/-- SPEC: MaterialX.PBRSpec.md L319-350. `lb_sincos_turn` of LightRT: `x = 4u - q` as a
binary32 value, `r = x · (π/2)` rounded, the sine and cosine kernels of `VerifiedTrig`, and the
quadrant `q`. -/
def turnSincos (q : ℕ) (x : ℚ) : SinCos :=
  let r := (Binary32.mul (Binary32.roundRat x).bits halfPiBits).bits
  let z := (Binary32.mul r r).bits
  let s := (Binary32.mul r (horner (roundedCoefficients sineCoefficients) z)).bits
  let c := horner (roundedCoefficients cosineCoefficients) z
  reconstruct q s c

/-- **Sine and cosine of a full turn.** For `|x| ≤ 1/2` and any quadrant `q`, the result is
within `2^-20` of `sin` and `cos` of `(π/2)(x + q)`. -/
theorem turnSincos_error (q : ℕ) (x : ℚ) (hx : |x| ≤ 1 / 2) :
    |(value (turnSincos q x).sinBits : ℝ) - Real.sin ((π / 2) * ((x : ℝ) + (q : ℝ)))| ≤
        (2 : ℝ) ^ (-20 : Int) ∧
      |(value (turnSincos q x).cosBits : ℝ) - Real.cos ((π / 2) * ((x : ℝ) + (q : ℝ)))| ≤
        (2 : ℝ) ^ (-20 : Int) := by
  set r4 := (Binary32.roundRat x).bits with hr4
  have hxs : |x| < 2 := by linarith
  have hr4f : exponent r4 < 255 := Binary32.roundRat_finite_of_small x hxs
  have hr4e : |value r4 - x| ≤ pow2 (-24) := Binary32.roundRat_small_error x hxs
  have hu : pow2 (-24) ≤ (1 : ℚ) / 1000 := by norm_num [pow2]
  have hr4b : |value r4| ≤ 501 / 1000 := by
    have := abs_sub_abs_le_abs_sub (value r4) x; linarith
  have hpv : value halfPiBits = 13176795 / 8388608 := halfPiBits_value
  have hps : |value r4 * value halfPiBits| < 2 := by
    rw [abs_mul, hpv]; rw [abs_of_pos (by norm_num : (0 : ℚ) < 13176795 / 8388608)]
    nlinarith [abs_nonneg (value r4)]
  have hm := Binary32.mul_small_error r4 halfPiBits hr4f halfPiBits_finite hps
  set r := (Binary32.mul r4 halfPiBits).bits with hr
  have hrf : exponent r < 255 := Binary32.mul_small_finite r4 halfPiBits hr4f halfPiBits_finite hps
  have hrb : |value r| ≤ 4 / 5 := by
    have h1 : |value r4 * value halfPiBits| ≤ 7880 / 10000 := by
      rw [abs_mul, hpv]; rw [abs_of_pos (by norm_num : (0 : ℚ) < 13176795 / 8388608)]
      nlinarith [abs_nonneg (value r4)]
    have := abs_sub_abs_le_abs_sub (value r) (value r4 * value halfPiBits); linarith
  -- the angle error: |value r - (π/2) x| ≤ 4 u
  set u : ℝ := (2 : ℝ) ^ (-24 : Int) with hudef
  have hpowq : ((pow2 (-24) : ℚ) : ℝ) = u := by norm_num [pow2, hudef]
  have hr4R : |(value r4 : ℝ) - (x : ℝ)| ≤ u := by
    have := (Rat.cast_le (K := ℝ)).2 hr4e; rw [← hpowq]
    push_cast [Rat.cast_abs] at this; exact_mod_cast this
  have hmR : |(value r : ℝ) - (value r4 : ℝ) * (value halfPiBits : ℝ)| ≤ u := by
    have := (Rat.cast_le (K := ℝ)).2 hm; rw [← hpowq]
    push_cast [Rat.cast_abs] at this; exact_mod_cast this
  have hpiR : |(value halfPiBits : ℝ) - π / 2| ≤ u := halfPiBits_error
  have hxR : |(x : ℝ)| ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hx; push_cast [Rat.cast_abs] at this; exact_mod_cast this
  have hpv' : (value halfPiBits : ℝ) = 13176795 / 8388608 := by
    rw [hpv]; norm_num
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    simp only [hudef]; norm_num
  have hθ : |(value r : ℝ) - π / 2 * (x : ℝ)| ≤ 4 * u := by
    have e : (value r : ℝ) - π / 2 * (x : ℝ) =
        ((value r : ℝ) - (value r4 : ℝ) * (value halfPiBits : ℝ)) +
        ((value r4 : ℝ) - (x : ℝ)) * (value halfPiBits : ℝ) +
        (x : ℝ) * ((value halfPiBits : ℝ) - π / 2) := by ring
    rw [e]
    have h1 := abs_add_le (((value r : ℝ) - (value r4 : ℝ) * (value halfPiBits : ℝ)) +
        ((value r4 : ℝ) - (x : ℝ)) * (value halfPiBits : ℝ))
        ((x : ℝ) * ((value halfPiBits : ℝ) - π / 2))
    have h2 := abs_add_le ((value r : ℝ) - (value r4 : ℝ) * (value halfPiBits : ℝ))
        (((value r4 : ℝ) - (x : ℝ)) * (value halfPiBits : ℝ))
    have h3 : |((value r4 : ℝ) - (x : ℝ)) * (value halfPiBits : ℝ)| ≤ u * 2 := by
      rw [abs_mul, hpv']
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 13176795 / 8388608)]
      have := mul_le_mul_of_nonneg_right hr4R (by norm_num : (0 : ℝ) ≤ 13176795 / 8388608)
      linarith
    have h4 : |(x : ℝ) * ((value halfPiBits : ℝ) - π / 2)| ≤ 1 / 2 * u := by
      rw [abs_mul]; exact mul_le_mul hxR hpiR (abs_nonneg _) (by norm_num)
    have hsum := add_le_add (add_le_add hmR h3) h4
    refine h1.trans ((add_le_add_left h2 _).trans ?_)
    linarith
  -- the kernels
  have hsq := square_properties r hrf hrb
  have hsm := sine_machine_error r hrf hrb
  have hcm := cosine_horner_properties (Binary32.mul r r).bits hsq.1 hsq.2.1
  have hsr := sine_reduced_error r hrf hrb
  have hcr := cosine_reduced_error r hrf hrb
  have hu24 : (2 : ℝ) ^ (-24 : Int) = u := rfl
  have h20 : (2 : ℝ) ^ (-20 : Int) = 16 * u := by simp only [hudef]; norm_num
  rw [hu24] at hsr hcr
  have hsin : |(value (Binary32.mul r (horner (roundedCoefficients sineCoefficients)
      (Binary32.mul r r).bits)).bits : ℝ) - Real.sin (π / 2 * (x : ℝ))| ≤ 16 * u := by
    have a := abs_sin_sub_sin_le (value r : ℝ) (π / 2 * (x : ℝ))
    have b := abs_sub_le (value (Binary32.mul r (horner (roundedCoefficients sineCoefficients)
      (Binary32.mul r r).bits)).bits : ℝ) (Real.sin (value r : ℝ)) (Real.sin (π / 2 * (x : ℝ)))
    linarith [hsr, a, b, hθ]
  have hcos : |(value (horner (roundedCoefficients cosineCoefficients)
      (Binary32.mul r r).bits) : ℝ) - Real.cos (π / 2 * (x : ℝ))| ≤ 16 * u := by
    have a := abs_cos_sub_cos_le (value r : ℝ) (π / 2 * (x : ℝ))
    have b := abs_sub_le (value (horner (roundedCoefficients cosineCoefficients)
      (Binary32.mul r r).bits) : ℝ) (Real.cos (value r : ℝ)) (Real.cos (π / 2 * (x : ℝ)))
    linarith [hcr, a, b, hθ]
  have hqe := realQuadrant_error q _ _ (Real.sin (π / 2 * (x : ℝ))) (Real.cos (π / 2 * (x : ℝ)))
    (16 * u) hsin hcos
  have htrig := trig_quadrant q (π / 2 * (x : ℝ))
  have hout := reconstruct_value q (Binary32.mul r (horner (roundedCoefficients sineCoefficients)
    (Binary32.mul r r).bits)).bits (horner (roundedCoefficients cosineCoefficients)
    (Binary32.mul r r).bits) hsm.1 hcm.1
  have hang : π / 2 * ((x : ℝ) + (q : ℝ)) = π / 2 * (x : ℝ) + (q : ℝ) * (π / 2) := by ring
  rw [hang, ← h20] at *
  rw [← htrig] at hqe
  have h1 := congrArg Prod.fst hout
  have h2 := congrArg Prod.snd hout
  simp only [Prod.fst, Prod.snd] at h1 h2
  change |(value (reconstruct q _ _).sinBits : ℝ) - _| ≤ _ ∧ |(value (reconstruct q _ _).cosBits : ℝ) - _| ≤ _
  rw [h1, h2]
  exact hqe

end MtlxSpec.LightBsdf.Turn
