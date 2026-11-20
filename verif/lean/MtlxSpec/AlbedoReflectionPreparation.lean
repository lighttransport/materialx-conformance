import MtlxSpec.AlbedoOutgoingPower

namespace MtlxSpec.Transport

/-- SPEC: MaterialX.PBRSpec.md L1111-1165
Isotropic Smith root in the order used by the native reflection closure. -/
noncomputable def reflectionSmithRoot (alpha cosine : ℝ) : ℝ :=
  Real.sqrt (alpha^2 + (1-alpha^2)*cosine^2)

theorem reflectionSmithRoot_lower (alpha cosine : ℝ) (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    alpha ≤ reflectionSmithRoot alpha cosine := by
  apply Real.le_sqrt_of_sq_le
  have h : 0 ≤ 1-alpha^2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  nlinarith [mul_nonneg h (sq_nonneg cosine)]

theorem reflectionSmithRoot_unit (alpha : ℝ) (w : Vec) (hw : dot w w = 1) :
    reflectionSmithRoot alpha (w 2) =
      Real.sqrt ((alpha*w 0)^2 + (alpha*w 1)^2 + (w 2)^2) := by
  unfold reflectionSmithRoot
  congr 1
  unfold dot at hw
  linear_combination -alpha^2 * hw

/-- SPEC: MaterialX.PBRSpec.md L319-350
Exact real denotation of the native isotropic reflection factors, after cosine
and roughness preparation and before the final conversion. -/
noncomputable def reflectionPrecastReal (alpha hx hy hz nv nl fresnel scale tint : ℝ) : ℝ :=
  let d := (hx/alpha)^2 + (hy/alpha)^2 + hz^2
  let D := 1 / (Real.pi * alpha * alpha * d*d)
  let G := 2*nv*nl / (nv*reflectionSmithRoot alpha nl + nl*reflectionSmithRoot alpha nv)
  D*G*fresnel*scale*tint / (4*nv*nl)

theorem reflectionPrecastReal_cancel (alpha hx hy hz nv nl fresnel scale tint : ℝ)
    (hv : 0 < nv) (hl : 0 < nl) :
    reflectionPrecastReal alpha hx hy hz nv nl fresnel scale tint =
      let d := (hx/alpha)^2 + (hy/alpha)^2 + hz^2
      let D := 1 / (Real.pi * alpha * alpha * d*d)
      D*fresnel*scale*tint /
        (2*(nv*reflectionSmithRoot alpha nl + nl*reflectionSmithRoot alpha nv)) := by
  unfold reflectionPrecastReal
  dsimp only
  generalize nv*reflectionSmithRoot alpha nl + nl*reflectionSmithRoot alpha nv = den
  by_cases hd : den = 0
  · simp [hd]
  · field_simp [hv.ne', hl.ne', hd]
    <;> ring

theorem reflectionSmithDenominator_lower (alpha nv nl delta : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hd : 0 ≤ delta)
    (hv : delta ≤ nv) (hl : delta ≤ nl) :
    2 * delta * alpha ≤
      nv * reflectionSmithRoot alpha nl + nl * reflectionSmithRoot alpha nv := by
  have hV := mul_le_mul_of_nonneg_left (reflectionSmithRoot_lower alpha nl ha.le ha1) (hd.trans hv)
  have hL := mul_le_mul_of_nonneg_left (reflectionSmithRoot_lower alpha nv ha.le ha1) (hd.trans hl)
  nlinarith [mul_le_mul_of_nonneg_right hv ha.le, mul_le_mul_of_nonneg_right hl ha.le]

theorem sqrt_difference_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / Real.sqrt y := by
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hy)).2
  have hfactor : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)), ← abs_mul]
    congr 1
    calc
      _ = (Real.sqrt x)^2 - (Real.sqrt y)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt hy.le]
  calc
    _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg x)) (abs_nonneg _)
    _ = _ := hfactor

/-- Relative error in the squared roughness controls relative Smith-root error
uniformly in the view cosine, including the grazing limit. -/
theorem reflectionSmithRoot_squared_roughness_error (a2 b2 cosine eps : ℝ)
    (ha : 0 < a2) (hb : 0 ≤ b2) (hc : |cosine| ≤ 1) (he : 0 ≤ eps)
    (herror : |b2 - a2| ≤ eps * a2) :
    |Real.sqrt (b2 + (1 - b2) * cosine^2) -
      Real.sqrt (a2 + (1 - a2) * cosine^2)| ≤
        eps * Real.sqrt (a2 + (1 - a2) * cosine^2) := by
  let k := 1 - cosine^2
  have hk0 : 0 ≤ k := by
    obtain ⟨hc0, hc1⟩ := abs_le.mp hc
    dsimp only [k]
    nlinarith [mul_nonneg (show 0 ≤ 1 - cosine by linarith) (show 0 ≤ 1 + cosine by linarith)]
  let x := b2 + (1 - b2) * cosine^2
  let y := a2 + (1 - a2) * cosine^2
  have hx : x = k * b2 + cosine^2 := by dsimp [x, k]; ring
  have hy : y = k * a2 + cosine^2 := by dsimp [y, k]; ring
  have hx0 : 0 ≤ x := by rw [hx]; exact add_nonneg (mul_nonneg hk0 hb) (sq_nonneg _)
  have hy0 : 0 < y := by
    rw [hy]
    rcases eq_or_lt_of_le hk0 with hk | hk
    · have hc2 : cosine^2 = 1 := by dsimp [k] at hk; linarith
      rw [← hk, zero_mul, zero_add, hc2]
      norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos hk ha) (sq_nonneg _)
  have hrad : |x - y| ≤ eps * y := by
    rw [show x - y = k * (b2 - a2) by rw [hx, hy]; ring, abs_mul, abs_of_nonneg hk0]
    calc
      _ ≤ k * (eps * a2) := mul_le_mul_of_nonneg_left herror hk0
      _ ≤ eps * y := by rw [hy]; nlinarith [mul_nonneg he (sq_nonneg cosine)]
  have hs := Real.sqrt_pos.mpr hy0
  calc
    _ ≤ |x - y| / Real.sqrt y := sqrt_difference_le x y hx0 hy0
    _ ≤ eps * y / Real.sqrt y := div_le_div_of_nonneg_right hrad hs.le
    _ = _ := (div_eq_iff hs.ne').2 (by rw [mul_assoc, ← pow_two, Real.sq_sqrt hy0.le])

theorem reflectionPrecastReal_eq_kernel (alpha : ℝ) (view light half : Vec)
    (fresnel scale tint : ℝ)
    (hv : dot view view = 1) (hl : dot light light = 1)
    (hvz : 0 < view 2) (hlz : 0 < light 2) :
    reflectionPrecastReal alpha (half 0) (half 1) (half 2) (view 2) (light 2) fresnel scale tint =
      reflectionKernel
        (1 / (Real.pi * alpha * alpha *
          (dot (inverseAnisoAxes alpha alpha half) (inverseAnisoAxes alpha alpha half))^2))
        fresnel (1 / (1 + MtlxSpec.anisotropicSmithLambda alpha alpha (view 0) (view 1) (view 2) +
          MtlxSpec.anisotropicSmithLambda alpha alpha (light 0) (light 1) (light 2)))
        (view 2) (light 2) * scale * tint := by
  have hd : (half 0/alpha)^2 + (half 1/alpha)^2 + (half 2)^2 =
      dot (inverseAnisoAxes alpha alpha half) (inverseAnisoAxes alpha alpha half) := by
    simp [inverseAnisoAxes, dot, pow_two]
  have hg : 1 + MtlxSpec.anisotropicSmithLambda alpha alpha (view 0) (view 1) (view 2) +
        MtlxSpec.anisotropicSmithLambda alpha alpha (light 0) (light 1) (light 2) =
      (view 2*reflectionSmithRoot alpha (light 2) + light 2*reflectionSmithRoot alpha (view 2)) /
        (2*view 2*light 2) := by
    rw [reflectionSmithRoot_unit _ _ hv, reflectionSmithRoot_unit _ _ hl]
    unfold MtlxSpec.anisotropicSmithLambda
    field_simp [hvz.ne', hlz.ne']
    ring
  rw [reflectionPrecastReal_cancel _ _ _ _ _ _ _ _ _ hvz hlz]
  dsimp only
  rw [hd, hg]
  unfold reflectionKernel
  generalize view 2 * reflectionSmithRoot alpha (light 2) +
    light 2 * reflectionSmithRoot alpha (view 2) = den
  by_cases hden : den = 0
  · simp [hden]
  · field_simp [hvz.ne', hlz.ne', hden]
    <;> ring

end MtlxSpec.Transport
