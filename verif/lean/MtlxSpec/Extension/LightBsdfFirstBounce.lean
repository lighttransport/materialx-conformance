import MtlxSpec.Extension.LightBsdfSmithFirst
import MtlxSpec.Extension.LightBsdfHalfSupport
import MtlxSpec.Extension.LightBsdfWalkStep
import MtlxSpec.Extension.LightBsdfHalfDensity
import MtlxSpec.Extension.LightBsdfHalfPush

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
open MtlxSpec.LightBsdf.HalfSupport MtlxSpec.LightBsdf.HalfChange MtlxSpec.LightBsdf.HalfPush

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

/-- The half-vector `n` of the outgoing direction `c = (c_x, c_y, c_z)` and the view `v`, in disk coordinates. -/
noncomputable def hvOut (vx vy vz : ℝ) (c : ℝ × ℝ) : ℝ × ℝ := hvAt vx vy vz c (Nz c.1 c.2)

/-- **The single-bounce lobe in disk coordinates of `ωₒ`:** `D(n) F(v·n) G₂(v, ωₒ) / (4 v_z c_z)`, with `n` the
half-vector of `v` and `ωₒ`. Multiplied by `c_z` it is the density per solid angle `D F G₂ / (4 v_z)`, which is
the Smith BSDF `D F G₂ / (4 v_z c_z)` times the cosine `c_z`. -/
noncomputable def lobe (Fr : ℝ → ℝ) (a vx vy vz : ℝ) (c : ℝ × ℝ) : ℝ :=
  ggxD a a (hvOut vx vy vz c).1 (hvOut vx vy vz c).2 (Nz (hvOut vx vy vz c).1 (hvOut vx vy vz c).2) *
    Fr (vdotn vx vy vz (hvOut vx vy vz c)) * smithG2 a vz (Nz c.1 c.2) / (4 * vz * Nz c.1 c.2)

theorem measurable_Nz_comp {f : ℝ × ℝ → ℝ × ℝ} (hf : Measurable f) :
    Measurable fun c : ℝ × ℝ => Nz (f c).1 (f c).2 := by
  have h1 : Measurable fun c : ℝ × ℝ => (f c).1 := hf.fst
  have h2 : Measurable fun c : ℝ × ℝ => (f c).2 := hf.snd
  unfold Nz
  exact Real.continuous_sqrt.measurable.comp ((measurable_const.sub (h1.mul h1)).sub (h2.mul h2))

theorem measurable_lobe {Fr : ℝ → ℝ} (hFr : Measurable Fr) (a vx vy vz : ℝ) :
    Measurable (lobe Fr a vx vy vz) := by
  have h1 : Measurable (hvOut vx vy vz) := by
    have hN := measurable_Nz_comp (f := id) measurable_id
    unfold hvOut hvAt
    have hs : Measurable fun c : ℝ × ℝ => Real.sqrt ((c.1 + vx) ^ 2 + (c.2 + vy) ^ 2 + (Nz c.1 c.2 + vz) ^ 2) := by
      exact Real.continuous_sqrt.measurable.comp (by fun_prop)
    exact ((measurable_fst.add_const vx).div hs).prodMk ((measurable_snd.add_const vy).div hs)
  have h2 := measurable_vdotn vx vy vz
  have h3 := measurable_Nz_comp h1
  have h4 := measurable_Nz_comp (f := id) measurable_id
  have h5 := hFr.comp (h2.comp h1)
  have h6 : Measurable fun c : ℝ × ℝ => (hvOut vx vy vz c).1 := h1.fst
  have h7 : Measurable fun c : ℝ × ℝ => (hvOut vx vy vz c).2 := h1.snd
  unfold lobe ggxD smithG2 smithL
  simp only [id] at h4
  fun_prop

theorem Sp_eq (vx vy vz : ℝ) :
    Sp vx vy vz = Sv vx vy vz ∩ {q | 0 < lo vx vy vz q} := by
  ext q
  simp only [Sp, Sv, mem_setOf_eq, mem_inter_iff, tdot, cZ, lo, vdotn]
  tauto

theorem refl_eq (vx vy vz : ℝ) (q : ℝ × ℝ) : refl vx vy vz q = reflectMap vx vy vz q := rfl

theorem nz_reflect {vx vy vz : ℝ} (hv : vx * vx + vy * vy + vz * vz = 1) {x y : ℝ}
    (hd : 0 < 1 - x * x - y * y) (hc : 0 < cZ vx vy vz x y) :
    Nz (reflectMap vx vy vz (x, y)).1 (reflectMap vx vy vz (x, y)).2 = cZ vx vy vz x y := by
  have hu := reflect_unit hv hd
  unfold Nz reflectMap
  simp only []
  have : 1 - cX vx vy vz x y * cX vx vy vz x y - cY vx vy vz x y * cY vx vy vz x y =
      cZ vx vy vz x y * cZ vx vy vz x y := by nlinarith
  rw [this, Real.sqrt_mul_self hc.le]

theorem smithG2_nonneg {a v l : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) :
    0 ≤ smithG2 a v l := by
  have h1 := LobeError.smithL_pos ha hv.le hv1
  have h2 := LobeError.smithL_pos ha hl.le hl1
  unfold smithG2; positivity

/-- **Pointwise:** the weight of the normal `n` equals the lobe at `ωₒ = R(n)` times the Jacobian `4 t c_z / N`. -/
theorem pt_identity {Fr : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ Fr t) {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz)
    (hv : vx * vx + vy * vy + vz * vz = 1) (h : ℝ × ℝ → ℝ≥0∞) {x y : ℝ} (hp : (x, y) ∈ Sp vx vy vz) :
    ENNReal.ofReal (vndfXY a vx vy vz (x, y)) * (Ge Fr a vx vy vz (x, y) * h (refl vx vy vz (x, y))) =
      ENNReal.ofReal (4 * tdot vx vy vz x y * cZ vx vy vz x y / Nz x y) *
        (ENNReal.ofReal (lobe Fr a vx vy vz (reflectMap vx vy vz (x, y))) * h (reflectMap vx vy vz (x, y))) := by
  obtain ⟨hd, ht, hc⟩ := hp
  simp only [] at hd ht hc
  have hlo : 0 < lo vx vy vz (x, y) := hc
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hz1 : vz ≤ 1 := by nlinarith [mul_self_nonneg vx, mul_self_nonneg vy]
  have hc1 : cZ vx vy vz x y ≤ 1 := by
    have := reflect_unit hv hd
    nlinarith [sq_nonneg (cX vx vy vz x y), sq_nonneg (cY vx vy vz x y)]
  have hG1 := smithG1_pos ha hz hz1
  have hvn := vndfXY_eq ha hz hv (x, y) hd
  have hout : hvOut vx vy vz (reflectMap vx vy vz (x, y)) = (x, y) := by
    unfold hvOut
    rw [nz_reflect hv hd hc]
    exact hv_R hd ht
  have hG2 := smithG2_nonneg ha hz hz1 hc hc1
  have hD := ggxD_nonneg a a x y (Nz x y) ha ha
  have hvdot : vdotn vx vy vz (x, y) = tdot vx vy vz x y := rfl
  have hlob : lobe Fr a vx vy vz (reflectMap vx vy vz (x, y)) =
      ggxD a a x y (Nz x y) * Fr (tdot vx vy vz x y) * smithG2 a vz (cZ vx vy vz x y) /
        (4 * vz * cZ vx vy vz x y) := by
    unfold lobe
    rw [hout, nz_reflect hv hd hc, hvdot]
  have hge : Ge Fr a vx vy vz (x, y) =
      ENNReal.ofReal (Fr (tdot vx vy vz x y)) * ENNReal.ofReal (smithG2 a vz (cZ vx vy vz x y) / smithG1 a vz) := by
    unfold Ge; rw [if_pos hlo]; rfl
  have hR : 0 ≤ smithG2 a vz (cZ vx vy vz x y) / smithG1 a vz := div_nonneg hG2 hG1.le
  have hJ : 0 ≤ 4 * tdot vx vy vz x y * cZ vx vy vz x y / Nz x y := by positivity
  have hreal : vndfXY a vx vy vz (x, y) * Fr (tdot vx vy vz x y) *
        (smithG2 a vz (cZ vx vy vz x y) / smithG1 a vz) =
      4 * tdot vx vy vz x y * cZ vx vy vz x y / Nz x y *
        lobe Fr a vx vy vz (reflectMap vx vy vz (x, y)) := by
    rw [hlob, hvn]
    have : vdotn vx vy vz (x, y) = tdot vx vy vz x y := rfl
    have hvx : vx * (x, y).1 + vy * (x, y).2 + vz * Nz (x, y).1 (x, y).2 = tdot vx vy vz x y := rfl
    simp only [hvx]
    have ht0 : 0 < tdot vx vy vz x y := ht
    field_simp
  rw [refl_eq, hge]
  have e1 : ENNReal.ofReal (vndfXY a vx vy vz (x, y) * Fr (tdot vx vy vz x y) *
        (smithG2 a vz (cZ vx vy vz x y) / smithG1 a vz)) =
      ENNReal.ofReal (vndfXY a vx vy vz (x, y)) * (ENNReal.ofReal (Fr (tdot vx vy vz x y)) *
        ENNReal.ofReal (smithG2 a vz (cZ vx vy vz x y) / smithG1 a vz)) := by
    rw [ENNReal.ofReal_mul' hR, ENNReal.ofReal_mul' (hF0 _), mul_assoc]
  calc ENNReal.ofReal (vndfXY a vx vy vz (x, y)) *
        (ENNReal.ofReal (Fr (tdot vx vy vz x y)) *
          ENNReal.ofReal (smithG2 a vz (cZ vx vy vz x y) / smithG1 a vz) * h (reflectMap vx vy vz (x, y)))
      = ENNReal.ofReal (vndfXY a vx vy vz (x, y) * Fr (tdot vx vy vz x y) *
          (smithG2 a vz (cZ vx vy vz x y) / smithG1 a vz)) * h (reflectMap vx vy vz (x, y)) := by
        rw [e1]; ring
    _ = ENNReal.ofReal (4 * tdot vx vy vz x y * cZ vx vy vz x y / Nz x y *
          lobe Fr a vx vy vz (reflectMap vx vy vz (x, y))) * h (reflectMap vx vy vz (x, y)) := by
        rw [hreal]
    _ = _ := by rw [ENNReal.ofReal_mul hJ]; ring

/-- The visible normals with an upward reflected direction are exactly `Sp`; elsewhere the weight vanishes. -/
theorem lintegral_Sv_eq_Sp (vx vy vz : ℝ) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : ∀ q, 0 < lo vx vy vz q ∨ f q = 0) :
    ∫⁻ q in Sv vx vy vz, f q = ∫⁻ q in Sp vx vy vz, f q := by
  rw [Sp_eq]
  have hmS : MeasurableSet (Sv vx vy vz) := by
    unfold Sv
    have hn : Measurable fun q : ℝ × ℝ => Nz q.1 q.2 := measurable_Nz_comp (f := id) measurable_id
    exact (measurableSet_lt measurable_const (by fun_prop :
        Measurable fun q : ℝ × ℝ => 1 - q.1 * q.1 - q.2 * q.2)).inter
      (measurableSet_lt measurable_const (by fun_prop :
        Measurable fun q : ℝ × ℝ => vx * q.1 + vy * q.2 + vz * Nz q.1 q.2))
  have hmL : MeasurableSet {q : ℝ × ℝ | 0 < lo vx vy vz q} :=
    measurableSet_lt measurable_const (measurable_lo vx vy vz)
  rw [← lintegral_indicator hmS, ← lintegral_indicator (hmS.inter hmL)]
  congr 1
  ext q
  by_cases hq : q ∈ Sv vx vy vz
  · by_cases hl : 0 < lo vx vy vz q
    · simp [indicator, hq, hl]
    · rcases hf q with h | h
      · exact absurd h hl
      · simp [indicator, hq, hl, h]
  · simp [indicator, hq]

/-- **The first bounce is the Smith single-scattering lobe.** For a measurable `F : ℝ → [0, 1]` and every measurable
test function `h` of the outgoing direction, the expectation over the five draws of the walk's first bounce
(collision height, the two draws of `lb_half`, the Fresnel coin and the escape draw) of
"reflect, point up, escape" times `h(ωₒ)` is
`∫_{ωₒ} h(ωₒ) · D(n) F(v·n) G₂(v, ωₒ) / (4 v_z) dω`, with `n` the half-vector of `v` and `ωₒ`;
in disk coordinates `c = (ωₒ)_{x,y}` the density is `lobe`, since `dω = dc / c_z`. -/
theorem first_bounce_bsdf {Fr : ℝ → ℝ} (hFr : Measurable Fr) (hF0 : ∀ t, 0 ≤ Fr t) (hF1 : ∀ t, Fr t ≤ 1)
    {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1)
    (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1,
        ∫⁻ r' in Ioo (0 : ℝ) 1,
        ev Fr a vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1)) r c r' *
          h (refl vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1))) =
      ∫⁻ c in {c : ℝ × ℝ | c.1 * c.1 + c.2 * c.2 < 1}, ENNReal.ofReal (lobe Fr a vx vy vz c) * h c := by
  rw [first_bounce_law hFr hF0 hF1 ha hz hv h hh]
  have hge : ∀ q, 0 < lo vx vy vz q ∨
      ENNReal.ofReal (vndfXY a vx vy vz q) * (Ge Fr a vx vy vz q * h (refl vx vy vz q)) = 0 := by
    intro q
    by_cases hl : 0 < lo vx vy vz q
    · exact Or.inl hl
    · right; simp [Ge, hl]
  rw [lintegral_Sv_eq_Sp vx vy vz _ hge]
  have hpt : ∀ q ∈ Sp vx vy vz,
      ENNReal.ofReal (vndfXY a vx vy vz q) * (Ge Fr a vx vy vz q * h (refl vx vy vz q)) =
        ENNReal.ofReal (4 * tdot vx vy vz q.1 q.2 * cZ vx vy vz q.1 q.2 / Nz q.1 q.2) *
          (ENNReal.ofReal (lobe Fr a vx vy vz (reflectMap vx vy vz q)) * h (reflectMap vx vy vz q)) := by
    intro q hq
    obtain ⟨x, y⟩ := q
    exact pt_identity hF0 ha hz hv h hq
  rw [setLIntegral_congr_fun (measurableSet_Sp vx vy vz) hpt]
  have := lchange_pos hv (fun c => ENNReal.ofReal (lobe Fr a vx vy vz c) * h c)
  rw [image_pos hv hz] at this
  rw [this]

/-- `Nz` of a point whose square is the complement: `√(z·z) = z` for `z > 0` in disk coordinates. -/
theorem Nz_of_unit {x y z : ℝ} (hz : 0 < z) (h : x * x + y * y + z * z = 1) : Nz x y = z := by
  unfold Nz
  rw [show 1 - x * x - y * y = z * z by linarith, Real.sqrt_mul_self hz.le]

theorem smithG2_comm (a v l : ℝ) : smithG2 a v l = smithG2 a l v := by
  unfold smithG2; ring

/-- The half-vector of two unit vectors is symmetric: swapping `v` and `ωₒ` does not change `n`, and
`v · n = ωₒ · n`. -/
theorem hvOut_symm {vx vy vz cx cy cz : ℝ} (hv : vx * vx + vy * vy + vz * vz = 1) (hvz : 0 < vz)
    (hc : cx * cx + cy * cy + cz * cz = 1) (hcz : 0 < cz) :
    hvOut vx vy vz (cx, cy) = hvOut cx cy cz (vx, vy) ∧
    vdotn vx vy vz (hvOut vx vy vz (cx, cy)) = vdotn cx cy cz (hvOut vx vy vz (cx, cy)) := by
  have e1 : Nz cx cy = cz := Nz_of_unit hcz hc
  have e2 : Nz vx vy = vz := Nz_of_unit hvz hv
  have hS : 0 < (cx + vx) ^ 2 + (cy + vy) ^ 2 + (cz + vz) ^ 2 := by positivity
  have hL := Real.sqrt_pos.2 hS
  have hLs := Real.mul_self_sqrt hS.le
  have hsym : hvOut vx vy vz (cx, cy) = hvOut cx cy cz (vx, vy) := by
    unfold hvOut hvAt
    simp only [e1, e2]
    refine Prod.ext ?_ ?_
    · simp only []
      rw [show (vx + cx) = cx + vx by ring, show (vy + cy) = cy + vy by ring, show vz + cz = cz + vz by ring]
    · simp only []
      rw [show (vx + cx) = cx + vx by ring, show (vy + cy) = cy + vy by ring, show vz + cz = cz + vz by ring]
  refine ⟨hsym, ?_⟩
  unfold hvOut vdotn
  simp only [e1]
  unfold hvAt Nz
  simp only []
  generalize Real.sqrt ((cx + vx) ^ 2 + (cy + vy) ^ 2 + (cz + vz) ^ 2) = L at hL hLs ⊢
  have hn : 1 - (cx + vx) / L * ((cx + vx) / L) - (cy + vy) / L * ((cy + vy) / L) = ((cz + vz) / L) ^ 2 := by
    field_simp; nlinarith [hLs]
  rw [hn, Real.sqrt_sq (by positivity)]
  field_simp
  nlinarith [hv, hc]

/-- **Reciprocity of the first bounce.** The lobe `D F G₂ / (4 v_z c_z)` is unchanged when the view `v` and the
outgoing direction `ωₒ = (c_x, c_y, √(1 - c_x² - c_y²))` are swapped, for a Fresnel value that depends only on
`v · n`: the half-vector `n`, the value `v · n = ωₒ · n` and `G₂` are all symmetric. -/
theorem lobe_reciprocal (Fr : ℝ → ℝ) (a : ℝ) {vx vy vz cx cy : ℝ} (hz : 0 < vz)
    (hv : vx * vx + vy * vy + vz * vz = 1) (hc : 0 < 1 - cx * cx - cy * cy) :
    lobe Fr a vx vy vz (cx, cy) = lobe Fr a cx cy (Nz cx cy) (vx, vy) := by
  have hcz : 0 < Nz cx cy := Real.sqrt_pos.2 hc
  have hcu : cx * cx + cy * cy + Nz cx cy * Nz cx cy = 1 := by
    have : Nz cx cy * Nz cx cy = 1 - cx * cx - cy * cy := Real.mul_self_sqrt hc.le
    linarith
  have hvz : Nz vx vy = vz := Nz_of_unit hz hv
  obtain ⟨hn, hd⟩ := hvOut_symm hv hz hcu hcz
  unfold lobe
  simp only [hvz]
  rw [← hn, ← hd, smithG2_comm a vz]
  ring

end MtlxSpec.LightBsdf.FirstBounce
