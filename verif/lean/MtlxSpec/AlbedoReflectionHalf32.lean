import MtlxSpec.Binary32Projection

namespace MtlxSpec.AlbedoTableCert
open Binary32

/-- SPEC: MaterialX.PBRSpec.md L319-350
Binary32 reconstruction of the isotropic tangential half-vector component.
The input is the finite decoded cosine in the physical interval. -/
def reflectionHalfRadicand32 (z : Rat) : Result :=
  roundRat (1 - value (roundRat (z*z) false).bits) false

/-- SPEC: MaterialX.PBRSpec.md L319-350
Value after correctly rounding the square root of the prepared radicand. -/
def reflectionHalfX32 (z : Rat) : Rat :=
  magnitudeRat (sqrtNearest (value (reflectionHalfRadicand32 z).bits))

/-- SPEC: MaterialX.PBRSpec.md L319-350
The nonnegative binary32 encoding of the reconstructed tangent. -/
def reflectionHalfXBits32 (z : Rat) : Bits :=
  pack false (sqrtNearest (value (reflectionHalfRadicand32 z).bits))

theorem reflectionHalfXBits32_value (z : Rat) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    value (reflectionHalfXBits32 z) = reflectionHalfX32 z := by
  have hp : z*z ≤ 1 := by nlinarith
  obtain ⟨ha, hb⟩ := roundRat_unit_interval (z*z) (mul_nonneg hz hz) hp
  obtain ⟨hc, hd⟩ := roundRat_unit_interval _ (sub_nonneg.mpr hb) (by linarith)
  have hmax : (1 : Rat) ≤ magnitudeRat maxFinite := by norm_num [magnitudeRat, maxFinite, pow2]
  unfold reflectionHalfXBits32 reflectionHalfX32 reflectionHalfRadicand32
  simp only [value_pack false _ (sqrtNearest_le_max _ hc (hd.trans hmax)),
    Bool.false_eq_true, ite_false]

theorem reflectionHalfRadicand32_eq_sub_mul (z : Bits) (hf : exponent z < 255)
    (hz : 0 ≤ value z) (hz1 : value z ≤ 1) :
    reflectionHalfRadicand32 (value z) = sub oneBits (mul z z).bits := by
  have hp : value z * value z ≤ 1 := by nlinarith
  have hsmall : |value z * value z| < 2 := by
    rw [abs_of_nonneg (mul_nonneg hz hz)]
    linarith
  have hmul := mul_of_finite z z hf hf
  have hprod : mul z z = roundRat (value z * value z) false := by
    simpa using hmul
  have hmf : exponent (mul z z).bits < 255 := by
    rw [hprod]
    exact roundRat_finite_of_small _ hsmall _
  have hof : exponent oneBits < 255 := by decide
  have hneg : exponent (negate (mul z z).bits) < 255 := by
    rwa [exponent_negate]
  have hos : sign oneBits = false := by decide
  unfold reflectionHalfRadicand32 sub
  rw [add_of_finite _ _ hof hneg, oneBits_value, value_negate _ hmf, hos, Bool.false_and]
  rw [hprod, sub_eq_add_neg]

private theorem sqrtMagnitude_unit_error (a : Bits) (hf : exponent a < 255)
    (ha : 0 ≤ value a) (ha1 : value a ≤ 1) :
    let r := (magnitudeRat (sqrtNearest (value a)) : ℝ)
    0 ≤ r ∧ r ≤ 1 ∧ |r - Real.sqrt (value a : ℝ)| ≤ (pow2 (-24) : ℝ) := by
  let q := value a
  let n := sqrtNearest q
  let r : ℝ := magnitudeRat n
  have hqr : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hmax : q ≤ magnitudeRat maxFinite := (le_abs_self _).trans (finite_abs_bound a hf)
  have hroot : Real.sqrt (q : ℝ) ≤ 1 := by
    have hs := Real.sq_sqrt hqr
    nlinarith [Real.sqrt_nonneg (q : ℝ)]
  have hr0 : 0 ≤ r := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg n)
  have hone : magnitudeRat 1065353216 = 1 := by norm_num [magnitudeRat, pow2]
  have hn := sqrtNearest_nearest q ha hmax 1065353216 (by norm_num [maxFinite])
  rw [hone, Rat.cast_one] at hn
  have hr1 : r ≤ 1 := by
    change |r - Real.sqrt (q : ℝ)| ≤ _ at hn
    have hright := (abs_le.mp (hn.trans_eq (abs_of_nonneg (sub_nonneg.mpr hroot)))).2
    linarith
  refine ⟨hr0, hr1, ?_⟩
  by_cases hz : q = 0
  · have he := sqrtNearest_nearest q ha hmax 0 (by norm_num [maxFinite])
    simpa [q, hz, magnitudeRat_zero] using he.trans (by norm_num [magnitudeRat_zero, hz, pow2])
  · have hm : 1 ≤ magnitude a := by
      by_contra! hm
      have hm0 : magnitude a = 0 := by omega
      have he := finite_abs_value a hf
      rw [hm0, magnitudeRat_zero, abs_of_nonneg ha] at he
      exact hz he
    have hmin : pow2 (-149) ≤ q := by
      change pow2 (-149) ≤ value a
      have he := finite_abs_value a hf
      rw [abs_of_nonneg ha] at he
      rw [he, ← show magnitudeRat 1 = pow2 (-149) by norm_num [magnitudeRat, pow2]]
      exact magnitudeRat_strictMono.monotone hm
    have hp : (0 : ℝ) ≤ (pow2 (-24) : ℝ) := by unfold pow2; positivity
    have he := sqrtNearest_relative_error q hmin hmax
    have hcast : (pow2 (-24) : ℝ) = (2 : ℝ)^(-24 : Int) := by norm_num [pow2]
    rw [← hcast] at he
    exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hroot hp])

/-- The reconstructed tangent decodes to a value in the unit interval,
including at either endpoint of the prepared normal cosine. -/
theorem reflectionHalfXBits32_decodes_unit (z : Rat) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    toRat (reflectionHalfXBits32 z) = some (reflectionHalfX32 z) ∧
      0 ≤ reflectionHalfX32 z ∧ reflectionHalfX32 z ≤ 1 := by
  let h2 := value (roundRat (z*z) false).bits
  let a := (reflectionHalfRadicand32 z).bits
  have hp : z*z ≤ 1 := by nlinarith
  obtain ⟨hh0, hh1⟩ := roundRat_unit_interval (z*z) (mul_nonneg hz hz) hp
  have hr0 : 0 ≤ 1-h2 := sub_nonneg.mpr hh1
  have hr1 : 1-h2 ≤ 1 := by linarith only [show 0 ≤ h2 from hh0]
  obtain ⟨ha0, ha1⟩ := roundRat_unit_interval (1-h2) hr0 hr1
  have haf : exponent a < 255 := roundRat_finite_of_small _
    (by rw [abs_of_nonneg hr0]; linarith) _
  have hmax : (1 : Rat) ≤ magnitudeRat maxFinite := by decide +kernel
  have hm := sqrtNearest_le_max (value a) ha0 (ha1.trans hmax)
  have ⟨hx0, hx1, _⟩ := sqrtMagnitude_unit_error a haf ha0 ha1
  change 0 ≤ (reflectionHalfX32 z : ℝ) at hx0
  change (reflectionHalfX32 z : ℝ) ≤ 1 at hx1
  refine ⟨?_, by exact_mod_cast hx0, by exact_mod_cast hx1⟩
  let m := sqrtNearest (value a)
  have hmb : m ≤ maxFinite := hm
  have hword : m < 2147483648 := by norm_num [maxFinite] at hmb; omega
  have hfin : exponent (pack false m) ≠ 255 := by
    unfold exponent
    rw [magnitude_pack false m hword]
    norm_num [maxFinite] at hmb
    omega
  change toRat (pack false m) = some (magnitudeRat m)
  simp [toRat, hfin, magnitude_pack false m hword, sign_pack false m hword]

/-- The squared reconstructed tangent differs from the ideal complement by
at most four binary32 half-ULPs on the entire physical cosine interval. -/
theorem reflectionHalfX32_square_error (z : Rat) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    |(reflectionHalfX32 z : ℝ)^2 - (1 - (z : ℝ)^2)| ≤ 4 * (pow2 (-24) : ℝ) := by
  let h2 := value (roundRat (z*z) false).bits
  let a := (reflectionHalfRadicand32 z).bits
  have hprod : z*z ≤ 1 := by nlinarith
  have hh := roundRat_unit_interval (z*z) (mul_nonneg hz hz) hprod
  have hr0 : 0 ≤ 1-h2 := sub_nonneg.mpr hh.2
  have hr1 : 1-h2 ≤ 1 := by simpa using hh.1
  have har := roundRat_unit_interval (1-h2) hr0 hr1
  have hfin : exponent a < 255 := roundRat_finite_of_small _ (by rw [abs_of_nonneg hr0]; linarith) _
  have he1 := roundRat_small_error (z*z) (by rw [abs_of_nonneg (mul_nonneg hz hz)]; linarith) false
  have he2 := roundRat_small_error (1-h2) (by rw [abs_of_nonneg hr0]; linarith) false
  obtain ⟨hx0, hx1, hxerr⟩ := sqrtMagnitude_unit_error a hfin har.1 har.2
  let u : ℝ := pow2 (-24)
  let x : ℝ := reflectionHalfX32 z
  let y : ℝ := Real.sqrt (value a : ℝ)
  change 0 ≤ x at hx0
  change x ≤ 1 at hx1
  change |x-y| ≤ u at hxerr
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hva : (0 : ℝ) ≤ (value a : ℝ) := by exact_mod_cast har.1
  have hva1 : (value a : ℝ) ≤ 1 := by exact_mod_cast har.2
  have hy1 : y ≤ 1 := by dsimp [y]; nlinarith [Real.sq_sqrt hva, hy0]
  have hs : y^2 = (value a : ℝ) := Real.sq_sqrt hva
  have hxy : |x^2-y^2| ≤ 2*u := by
    rw [show x^2-y^2=(x-y)*(x+y) by ring, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
    exact (mul_le_mul hxerr (by linarith [hx1,hy1]) (add_nonneg hx0 hy0)
      (by norm_num [u,pow2])).trans_eq (mul_comm _ _)
  have h1 : |(h2 : ℝ) - (z : ℝ)*(z : ℝ)| ≤ u := by
    change |(value (roundRat (z*z) false).bits : ℝ) - (z : ℝ)*(z : ℝ)| ≤ (pow2 (-24) : ℝ)
    exact_mod_cast he1
  have h2' : |(value a : ℝ) - (1 - (h2 : ℝ))| ≤ u := by
    change |(value (roundRat (1-h2) false).bits : ℝ) - (1 - (h2 : ℝ))| ≤ (pow2 (-24) : ℝ)
    exact_mod_cast he2
  change |x^2 - (1 - (z : ℝ)^2)| ≤ 4*u
  rw [hs] at hxy
  rw [abs_le] at hxy h1 h2' ⊢
  constructor <;> nlinarith only [hxy.1,hxy.2,h1.1,h1.2,h2'.1,h2'.2]

/-- One-sided amplification of the exact GGX distribution caused by the
binary32 reconstruction alone. The denominator condition makes the bound
explicit at small roughness. -/
theorem reflectionHalfX32_distribution_upper (z : Rat) (alpha : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (hbudget : 4 * (pow2 (-24) : ℝ) < alpha^2) :
    let ideal := (1 - (z : ℝ)^2) / alpha^2 + (z : ℝ)^2
    let actual := (reflectionHalfX32 z : ℝ)^2 / alpha^2 + (z : ℝ)^2
    let rel := 4 * (pow2 (-24) : ℝ) / alpha^2
    0 < actual ∧
      1 / (Real.pi * alpha^2 * actual^2) ≤
        (1 / (Real.pi * alpha^2 * ideal^2)) / (1-rel)^2 := by
  intro ideal actual rel
  have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz1R : (z : ℝ) ≤ 1 := by exact_mod_cast hz1
  have hz2 : (z : ℝ)^2 ≤ 1 := by nlinarith
  have ha2 : 0 < alpha^2 := sq_pos_of_pos ha
  have ha2' : alpha^2 ≤ 1 := by nlinarith
  have hid : 1 ≤ ideal := by
    have hq : 1 - (z : ℝ)^2 ≤ (1 - (z : ℝ)^2) / alpha^2 :=
      (le_div_iff₀ ha2).2 (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hz2) (sub_nonneg.mpr ha2')])
    dsimp only [ideal]
    linarith
  have hrel : 0 ≤ rel := by dsimp [rel, pow2]; positivity
  have hrel1 : rel < 1 := (div_lt_one ha2).2 hbudget
  have hgap : actual - ideal = ((reflectionHalfX32 z : ℝ)^2 - (1 - (z : ℝ)^2)) / alpha^2 := by
    dsimp only [actual, ideal]
    ring
  have hdiff : -rel ≤ actual - ideal := by
    rw [hgap, show -rel = -(4 * (pow2 (-24) : ℝ)) / alpha^2 by simp [rel, neg_div]]
    exact div_le_div_of_nonneg_right (abs_le.mp (reflectionHalfX32_square_error z hz hz1)).1 ha2.le
  have hlo : (1-rel)*ideal ≤ actual := by nlinarith [mul_nonneg hrel (sub_nonneg.mpr hid)]
  have hpos : 0 < (1-rel)*ideal := mul_pos (sub_pos.mpr hrel1) (by linarith)
  have hden : Real.pi * alpha^2 * ((1-rel)*ideal)^2 ≤ Real.pi * alpha^2 * actual^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ actual + (1-rel)*ideal by linarith)])
      (mul_nonneg Real.pi_pos.le ha2.le)
  refine ⟨hpos.trans_le hlo, ?_⟩
  calc
    _ ≤ 1 / (Real.pi * alpha^2 * ((1-rel)*ideal)^2) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos (mul_pos Real.pi_pos ha2) (sq_pos_of_pos hpos)) hden
    _ = _ := by
      have hideal : ideal ≠ 0 := by linarith
      field_simp [Real.pi_ne_zero, ha.ne', hideal, (sub_pos.mpr hrel1).ne']

end MtlxSpec.AlbedoTableCert
