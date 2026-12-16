import MtlxSpec.Extension.LightBsdfSmithFirst
import MtlxSpec.Extension.LightBsdfHalfSupport
import MtlxSpec.Extension.LightBsdfWalkStep
import MtlxSpec.Extension.LightBsdfHalfDensity

/-! EXT-SUPPORT: EXT-003 — the first bounce of the walk, as an expectation over its uniform draws.

The walk's first bounce uses five independent uniforms: the collision draw `r`, the two normal draws `(u₁, u₂)`,
the Fresnel coin `c` and the escape draw `r'` of the next step. Its first-order contribution is the event
"reflect (`c < F`), the reflected direction points up, and the ray escapes (`r' ≤ x^{Λₒ}`)", weighted by `f(n)`.
Here `x = downHeight (1 + Λᵢ) 1 r`, and `Λₒ` is the Smith `Λ` of the reflected direction.

This file proves the two scalar integrals (coin and escape), that the reflected direction is a unit vector,
and the law of the whole event (`first_bounce_law`). -/

namespace MtlxSpec.LightBsdf.FirstBounce

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.Walk MtlxSpec.LightBsdf.SmithFirst MtlxSpec.LobeError
open MtlxSpec.LightBsdf.HalfStretch MtlxSpec.LightBsdf.HalfVndf MtlxSpec.LightBsdf.HalfDensity MtlxSpec.LightBsdf.HalfCap
open MtlxSpec.LightBsdf.HalfSupport

/-- `v · n` for `n = (q, N(q))`. -/
noncomputable def vdotn (vx vy vz : ℝ) (q : ℝ × ℝ) : ℝ := vx * q.1 + vy * q.2 + vz * Nz q.1 q.2

/-- The `z`-component of the reflected direction `2 (v·n) n - v`. -/
noncomputable def lo (vx vy vz : ℝ) (q : ℝ × ℝ) : ℝ := 2 * vdotn vx vy vz q * Nz q.1 q.2 - vz

/-- The reflected direction is a unit vector, so its `z`-component is at most one. -/
theorem lo_le_one {vx vy vz : ℝ} (hv : vx * vx + vy * vy + vz * vz = 1) {q : ℝ × ℝ}
    (hq : 0 < 1 - q.1 * q.1 - q.2 * q.2) : lo vx vy vz q ≤ 1 := by
  have hNs : Nz q.1 q.2 * Nz q.1 q.2 = 1 - q.1 * q.1 - q.2 * q.2 := Real.mul_self_sqrt hq.le
  unfold lo vdotn
  set N := Nz q.1 q.2
  set d := vx * q.1 + vy * q.2 + vz * N with hd
  -- |ωo|² = 1 with ωo = 2 d (q, N) - v
  have hsum : (2 * d * q.1 - vx) ^ 2 + (2 * d * q.2 - vy) ^ 2 + (2 * d * N - vz) ^ 2 = 1 := by
    have : (q.1 * q.1 + q.2 * q.2 + N * N) = 1 := by linarith
    have e : (2 * d * q.1 - vx) ^ 2 + (2 * d * q.2 - vy) ^ 2 + (2 * d * N - vz) ^ 2 =
        4 * d ^ 2 * (q.1 * q.1 + q.2 * q.2 + N * N) - 4 * d * (vx * q.1 + vy * q.2 + vz * N) +
          (vx * vx + vy * vy + vz * vz) := by ring
    rw [e, this, hv, ← hd]; ring
  nlinarith [sq_nonneg (2 * d * q.1 - vx), sq_nonneg (2 * d * q.2 - vy)]

/-- **Fresnel coin:** `∫₀¹ 1{c < F} dc = F` for `F ∈ [0, 1]`. -/
theorem lintegral_coin {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    ∫⁻ c in Ioo (0 : ℝ) 1, (Iio F).indicator (fun _ => (1 : ℝ≥0∞)) c = ENNReal.ofReal F := by
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_const, Measure.restrict_apply measurableSet_Iio,
    one_mul]
  have : Iio F ∩ Ioo (0 : ℝ) 1 = Ioo 0 F := by
    ext c; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
    · rintro ⟨h, h2, _⟩; exact ⟨h2, h⟩
    · rintro ⟨h2, h⟩; exact ⟨h, h2, by linarith⟩
  rw [this, Real.volume_Ioo]; simp

/-- **Escape draw:** `∫₀¹ 1{r' ≤ y} dr' = y` for `y ∈ [0, 1]`. -/
theorem lintegral_escape {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∫⁻ r in Ioo (0 : ℝ) 1, (Iic y).indicator (fun _ => (1 : ℝ≥0∞)) r = ENNReal.ofReal y := by
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, Measure.restrict_apply measurableSet_Iic,
    one_mul]
  refine le_antisymm ?_ ?_
  · calc volume (Iic y ∩ Ioo (0 : ℝ) 1) ≤ volume (Ioc 0 y) :=
          measure_mono fun c hc => ⟨hc.2.1, hc.1⟩
      _ = ENNReal.ofReal y := by rw [Real.volume_Ioc]; simp
  · calc ENNReal.ofReal y = volume (Ioo 0 y) := by rw [Real.volume_Ioo]; simp
      _ ≤ volume (Iic y ∩ Ioo (0 : ℝ) 1) :=
          measure_mono fun c hc => ⟨hc.2.le, hc.1, by linarith [hc.2]⟩

/-- `∫₀¹ x(r)^p dr` for the collision height `x(r) = downHeight k 1 r`, over the open interval. -/
theorem exit_rint {k p : ℝ} (hk : 0 < k) (hp : 0 ≤ p) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (downHeight k 1 r ^ p) = ENNReal.ofReal (k / (k + p)) := by
  rw [← down_exit_integral hk hp]
  unfold downCollision
  rw [lintegral_map (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ p))
    (by unfold downHeight; fun_prop)]
  exact setLIntegral_congr Ioo_ae_eq_Icc

/-- The first-order weight of a normal `n`: Fresnel reflection, upward reflected direction, and the Smith
exit probability `G₂ / G₁`. -/
noncomputable def Ge (Fr : ℝ → ℝ) (a vx vy vz : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < lo vx vy vz q then
    ENNReal.ofReal (Fr (vdotn vx vy vz q)) * ENNReal.ofReal (smithG2 a vz (lo vx vy vz q) / smithG1 a vz)
  else 0

theorem ratio_eq {a v l : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) :
    (1 + lam a v) / ((1 + lam a v) + lam a l) = smithG2 a v l / smithG1 a v := by
  have h1 := lam_nonneg ha hv hv1
  have h2 := lam_nonneg ha hl hl1
  rw [smithG2_eq_lam ha hv hv1 hl hl1, smithG1_eq_lam ha hv hv1]
  have : 0 < 1 + lam a v := by linarith
  have : 0 < 1 + lam a v + lam a l := by linarith
  field_simp

/-- **The coin, escape and collision draws integrate to the Smith weight.** For a normal `n` in the disk. -/
theorem inner_first {Fr : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ Fr t) (hF1 : ∀ t, Fr t ≤ 1) {a vx vy vz : ℝ}
    (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1) {q : ℝ × ℝ}
    (hq : 0 < 1 - q.1 * q.1 - q.2 * q.2) (g : ℝ≥0∞) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1, ∫⁻ r' in Ioo (0 : ℝ) 1,
        (Iio (Fr (vdotn vx vy vz q))).indicator (fun _ => (1 : ℝ≥0∞)) c *
          (if 0 < lo vx vy vz q then
            (Iic (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))).indicator (fun _ => (1 : ℝ≥0∞)) r'
           else 0) * g = Ge Fr a vx vy vz q * g := by
  have hz1 : vz ≤ 1 := by nlinarith [mul_self_nonneg vx, mul_self_nonneg vy]
  by_cases hlo : 0 < lo vx vy vz q
  · have hlo1 := lo_le_one hv hq
    have hΛ := lam_nonneg ha hlo hlo1
    have hΛz := lam_nonneg ha hz hz1
    simp only [if_pos hlo]
    set F := Fr (vdotn vx vy vz q) with hFdef
    have hk : 0 < 1 + lam a vz := by linarith
    have step : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫⁻ c in Ioo (0 : ℝ) 1, ∫⁻ r' in Ioo (0 : ℝ) 1,
          (Iio F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (Iic (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))).indicator
              (fun _ => (1 : ℝ≥0∞)) r' * g =
        ENNReal.ofReal F * (g * ENNReal.ofReal (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))) := by
      intro r hr
      have hx := downHeight_mem (k := 1 + lam a vz) (u := 1) hk zero_le_one hr.1.le hr.2.le
      have hy0 : 0 ≤ downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q) := Real.rpow_nonneg hx.1 _
      have hy1 : downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q) ≤ 1 :=
        Real.rpow_le_one hx.1 hx.2 hΛ
      have inner : ∀ c : ℝ, ∫⁻ r' in Ioo (0 : ℝ) 1, (Iio F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (Iic (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))).indicator
              (fun _ => (1 : ℝ≥0∞)) r' * g =
          (Iio F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (g * ENNReal.ofReal (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))) := by
        intro c
        have e : ∀ r' : ℝ, (Iio F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (Iic (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))).indicator
              (fun _ => (1 : ℝ≥0∞)) r' * g =
            ((Iio F).indicator (fun _ => (1 : ℝ≥0∞)) c * g) *
              (Iic (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))).indicator
                (fun _ => (1 : ℝ≥0∞)) r' := fun r' => mul_right_comm _ _ _
        simp only [e]
        rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Iic), lintegral_escape hy0 hy1]
        ring
      simp only [inner]
      rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Iio), lintegral_coin (hF0 _) (hF1 _)]
    have hmeas : Measurable fun r : ℝ =>
        ENNReal.ofReal (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q)) := by
      unfold downHeight; fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ioo step, lintegral_const_mul _ (hmeas.const_mul g),
      lintegral_const_mul _ hmeas, exit_rint hk hΛ, ratio_eq ha hz hz1 hlo hlo1]
    simp only [Ge, if_pos hlo]
    ring
  · simp [hlo, Ge]

theorem measurable_lo (vx vy vz : ℝ) : Measurable (lo vx vy vz) := by
  unfold lo vdotn Nz; fun_prop

theorem measurable_vdotn (vx vy vz : ℝ) : Measurable (vdotn vx vy vz) := by
  unfold vdotn Nz; fun_prop

theorem measurable_Ge {Fr : ℝ → ℝ} (hFr : Measurable Fr) (a vx vy vz : ℝ) :
    Measurable (Ge Fr a vx vy vz) := by
  unfold Ge
  refine Measurable.ite (measurableSet_lt measurable_const (measurable_lo vx vy vz)) ?_ measurable_const
  have h1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (Fr (vdotn vx vy vz q)) :=
    ENNReal.measurable_ofReal.comp (hFr.comp (measurable_vdotn vx vy vz))
  have h2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (smithG2 a vz (lo vx vy vz q) / smithG1 a vz) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.div_const
    have := measurable_lo vx vy vz
    unfold smithG2 smithL
    fun_prop
  exact h1.mul h2

/-- The half-vector of `c = (q, cz)` with `cz + C > 0` lies strictly inside the disk. -/
theorem hvAt_mem {A B C cz : ℝ} (q : ℝ × ℝ) (h : cz + C ≠ 0) :
    0 < 1 - (hvAt A B C q cz).1 * (hvAt A B C q cz).1 - (hvAt A B C q cz).2 * (hvAt A B C q cz).2 := by
  have hS : 0 < (q.1 + A) ^ 2 + (q.2 + B) ^ 2 + (cz + C) ^ 2 := by
    have := sq_pos_of_ne_zero h
    positivity
  have hL := Real.sqrt_pos.2 hS
  have hLs := Real.mul_self_sqrt hS.le
  unfold hvAt
  simp only []
  generalize Real.sqrt ((q.1 + A) ^ 2 + (q.2 + B) ^ 2 + (cz + C) ^ 2) = L at hL hLs ⊢
  have : 1 - (q.1 + A) / L * ((q.1 + A) / L) - (q.2 + B) / L * ((q.2 + B) / L) = (cz + C) ^ 2 / (L * L) := by
    field_simp; nlinarith [hLs]
  rw [this]
  have := sq_pos_of_ne_zero h
  positivity

/-- The sampled normal of the stretched view, unstretched: `Φ` of the half-vector of the cap point. -/
noncomputable def samp (a vx vy vz z φ : ℝ) : ℝ × ℝ :=
  if 0 < z then
    stretchMap a (hvp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) (capXY z φ))
  else
    stretchMap a (hvm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) (capXY z φ))

theorem sqrt_one_sub_capXY {z φ : ℝ} (hz : -1 < z) (hz1 : z < 1) :
    Real.sqrt (1 - ((capXY z φ).1 * (capXY z φ).1 + (capXY z φ).2 * (capXY z φ).2)) = |z| := by
  have h : 0 < 1 - z * z := by nlinarith
  have hs := Real.mul_self_sqrt h.le
  have : 1 - ((capXY z φ).1 * (capXY z φ).1 + (capXY z φ).2 * (capXY z φ).2) = z * z := by
    simp only [capXY]
    nlinarith [sin_sq_add_cos_sq φ, hs]
  rw [this, Real.sqrt_mul_self_eq_abs]

theorem samp_mem {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1)
    {z φ : ℝ} (hz0 : z ≠ -(vz / Wv a vx vy vz)) (hzm : -1 < z) (hz1 : z < 1) :
    0 < 1 - (samp a vx vy vz z φ).1 * (samp a vx vy vz z φ).1 -
      (samp a vx vy vz z φ).2 * (samp a vx vy vz z φ).2 := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hc : 0 < vz / Wv a vx vy vz := div_pos hz hW
  have hWs := Wv_sq (vx := vx) (vy := vy) ha hz
  have hc1 : vz / Wv a vx vy vz ≤ 1 := by
    rw [div_le_one hW]; nlinarith [Wv_sq (vx := vx) (vy := vy) ha hz, mul_self_nonneg vx, mul_self_nonneg vy,
      mul_pos ha ha]
  have habs := sqrt_one_sub_capXY (φ := φ) hzm hz1
  unfold samp
  split_ifs with h
  · unfold hvp
    rw [habs, abs_of_pos h]
    exact stretch_mem ha (hvAt_mem (A := a * vx / Wv a vx vy vz) (B := a * vy / Wv a vx vy vz)
      (C := vz / Wv a vx vy vz) (cz := z) (capXY z φ) (fun h => hz0 (by linarith)))
  · unfold hvm
    rw [habs, abs_of_nonpos (not_lt.1 h), neg_neg]
    exact stretch_mem ha (hvAt_mem (A := a * vx / Wv a vx vy vz) (B := a * vy / Wv a vx vy vz)
      (C := vz / Wv a vx vy vz) (cz := z) (capXY z φ) (fun h => hz0 (by linarith)))

/-- The event of the first bounce for the normal `q`: Fresnel reflection (`c < F`), upward reflected direction,
and escape (`r' ≤ x^{Λₒ}`), where `x` is the collision height of the draw `r`. -/
noncomputable def ev (Fr : ℝ → ℝ) (a vx vy vz : ℝ) (q : ℝ × ℝ) (r c r' : ℝ) : ℝ≥0∞ :=
  (Iio (Fr (vdotn vx vy vz q))).indicator (fun _ => (1 : ℝ≥0∞)) c *
    (if 0 < lo vx vy vz q then
      (Iic (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))).indicator (fun _ => (1 : ℝ≥0∞)) r'
     else 0)

/-- The reflected direction in disk coordinates: `(ωₒ)_{x,y} = 2 (v·n) n_{x,y} - v_{x,y}`. -/
noncomputable def refl (vx vy vz : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * vdotn vx vy vz q * q.1 - vx, 2 * vdotn vx vy vz q * q.2 - vy)

theorem measurable_refl (vx vy vz : ℝ) : Measurable (refl vx vy vz) := by
  have := measurable_vdotn vx vy vz
  unfold refl; fun_prop

/-- **The first bounce of the walk has the Smith first-order lobe.** The walk draws the collision height `r`,
the normal `(u₁, u₂)` of `lb_half`, the Fresnel coin `c` and the escape draw `r'`. For every measurable test
function `h` of the outgoing direction, the expectation of `h(ωₒ)` on the event "reflect, point up, escape"
equals the integral over the visible normals of `vndfXY · F · G₂ / G₁ · h(ωₒ)`:
`E = ∫_{v·n > 0} (G₁ D (v·n) / (v_z N)) · F(v·n) · G₂(v, ωₒ) / G₁(v) · h(ωₒ) dn`. -/
theorem first_bounce_law {Fr : ℝ → ℝ} (hFr : Measurable Fr) (hF0 : ∀ t, 0 ≤ Fr t) (hF1 : ∀ t, Fr t ≤ 1)
    {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1)
    (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1,
        ∫⁻ r' in Ioo (0 : ℝ) 1,
        ev Fr a vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1)) r c r' *
          h (refl vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1))) =
      ∫⁻ q in Sv vx vy vz, ENNReal.ofReal (vndfXY a vx vy vz q) *
        (Ge Fr a vx vy vz q * h (refl vx vy vz q)) := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hC : 0 < vz / Wv a vx vy vz := div_pos hz hW
  have hC1 : vz / Wv a vx vy vz ≤ 1 := by
    rw [div_le_one hW]; nlinarith [Wv_sq (vx := vx) (vy := vy) ha hz, mul_self_nonneg vx, mul_self_nonneg vy,
      mul_pos ha ha]
  have hf : Measurable fun q => Ge Fr a vx vy vz q * h (refl vx vy vz q) :=
    (measurable_Ge hFr a vx vy vz).mul (hh.comp (measurable_refl vx vy vz))
  have hcongr : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1, ∫⁻ r' in Ioo (0 : ℝ) 1,
        ev Fr a vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1)) r c r' *
          h (refl vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1))) =
      Gpm (fun q => (fun q => Ge Fr a vx vy vz q * h (refl vx vy vz q))
            (stretchMap a (hvp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) q)))
          (fun q => (fun q => Ge Fr a vx vy vz q * h (refl vx vy vz q))
            (stretchMap a (hvm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) q)))
          (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1) := by
    intro p hp
    have hp1 := hp.1.1; have hp2 := hp.1.2; have hp3 := hp.2.1; have hp4 := hp.2.2
    set C := vz / Wv a vx vy vz
    have hz0 : 1 - (1 + C) * p.2 ≠ -C := by intro h; nlinarith
    have hzm : -1 < 1 - (1 + C) * p.2 := by nlinarith
    have hz1 : 1 - (1 + C) * p.2 < 1 := by nlinarith
    have hq := samp_mem ha hz hv hz0 hzm hz1 (φ := 2 * π * p.1)
    have key := inner_first hF0 hF1 ha hz hv hq (h (refl vx vy vz (samp a vx vy vz (1 - (1 + C) * p.2)
      (2 * π * p.1))))
    have e : ∀ q r c r', ev Fr a vx vy vz q r c r' = (Iio (Fr (vdotn vx vy vz q))).indicator (fun _ => (1 : ℝ≥0∞)) c *
        (if 0 < lo vx vy vz q then
          (Iic (downHeight (1 + lam a vz) 1 r ^ lam a (lo vx vy vz q))).indicator (fun _ => (1 : ℝ≥0∞)) r'
         else 0) := fun _ _ _ _ => rfl
    simp only [e]
    rw [key]
    unfold Gpm samp
    split_ifs <;> rfl
  rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
    vndf_law_support ha hz _ hf]

end MtlxSpec.LightBsdf.FirstBounce
