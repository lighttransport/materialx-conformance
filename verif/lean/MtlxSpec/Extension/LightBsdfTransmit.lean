import MtlxSpec.Extension.LightBsdfFirstBounce
import MtlxSpec.Extension.LightBsdfRefractPush
import MtlxSpec.Extension.LightBsdfWalkScatter

/-! EXT-SUPPORT: EXT-003 — the transmission lobe of the walk's first bounce and its reciprocity.

After a refraction `lb_walk` mirrors the direction, sets the height to `1 - x` and lets the ray escape with
probability `(1 - x)^{Λₒ}`. Averaged over the collision height this is `(1 + Λᵢ) B(1 + Λᵢ, 1 + Λₒ)`
(`trans_exit`), Smith's height-correlated transmission term over `G₁`. `transmission_law` puts the five draws
together, `transmission_btdf` gives the lobe `D (1 - F) B (v·n) √k / (v_z m² |ω_z|)` in the outgoing disk
coordinates, and `lobeT_reciprocal` shows that reversing the path multiplies it by `η²`. -/

namespace MtlxSpec.LightBsdf.Transmit

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.Walk MtlxSpec.LightBsdf.SmithFirst MtlxSpec.LobeError
open MtlxSpec.LightBsdf.HalfStretch MtlxSpec.LightBsdf.HalfVndf MtlxSpec.LightBsdf.HalfDensity
open MtlxSpec.LightBsdf.HalfCap MtlxSpec.LightBsdf.HalfSupport MtlxSpec.LightBsdf.FirstBounce
open MtlxSpec.LightBsdf.RefractJacobian MtlxSpec.LightBsdf.RefractPush

/-- `B(p, q) = ∫₀¹ x^{p-1} (1 - x)^{q-1} dx`. -/
noncomputable def betaR (p q : ℝ) : ℝ := ∫ x in Icc (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (q - 1)

theorem betaR_nonneg (p q : ℝ) : 0 ≤ betaR p q :=
  setIntegral_nonneg measurableSet_Icc fun x hx =>
    mul_nonneg (rpow_nonneg hx.1 _) (rpow_nonneg (by linarith [hx.2]) _)

theorem betaR_comm (p q : ℝ) : betaR p q = betaR q p := by
  unfold betaR
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun x : ℝ => x ^ (q - 1) * (1 - x) ^ (p - 1)) 1
  simp only [sub_self, sub_zero, sub_sub_cancel] at h
  rw [← h]
  congr 1
  ext x
  exact mul_comm _ _

theorem measurable_betaR (p : ℝ) : Measurable fun q => betaR p q := by
  unfold betaR
  have : StronglyMeasurable (Function.uncurry fun (q x : ℝ) => x ^ (p - 1) * (1 - x) ^ (q - 1)) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    fun_prop
  exact (this.integral_prod_right (ν := volume.restrict (Icc (0 : ℝ) 1))).measurable

/-- **The transmission exit probability:** the collision height of a downward ray at the top has the law
`downCollision k 1`, and the refracted ray escapes with probability `(1 - x)^p`: the average is `k B(k, p + 1)`. -/
theorem trans_exit {k p : ℝ} (hk : 1 ≤ k) (hp : 0 ≤ p) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - downHeight k 1 r) ^ p) =
      ENNReal.ofReal (k * betaR k (p + 1)) := by
  have hk0 : 0 < k := by linarith
  set f : ℝ → ℝ := fun x => 1 - x ^ k with hf
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (-(k * x ^ (k - 1))) (Ioo 0 1) x := fun x hx =>
    ((hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_sub 1).hasDerivWithinAt
  have hinj : InjOn f (Ioo (0 : ℝ) 1) := by
    intro x hx y hy h
    have h' : x ^ k = y ^ k := by simp only [hf] at h; linarith
    exact (rpow_left_inj hx.1.le hy.1.le hk0.ne').1 h'
  have himg : f '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := rpow_pos_of_pos hx.1 k
      have h2 := rpow_lt_one hx.1.le hx.2 hk0
      exact ⟨by simp only [hf]; linarith, by simp only [hf]; linarith⟩
    · intro hr
      have h0 : 0 ≤ 1 - r := by linarith [hr.2]
      refine ⟨(1 - r) ^ k⁻¹, ⟨rpow_pos_of_pos (by linarith [hr.2]) _,
        rpow_lt_one h0 (by linarith [hr.1]) (inv_pos.2 hk0)⟩, ?_⟩
      simp only [hf]
      rw [rpow_inv_rpow h0 hk0.ne']; ring
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo hder hinj
    (fun r => ENNReal.ofReal ((1 - downHeight k 1 r) ^ p))
  rw [himg] at h
  rw [h]
  have e : ∀ x ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal |-(k * x ^ (k - 1))| *
      ENNReal.ofReal ((1 - downHeight k 1 (f x)) ^ p) =
      ENNReal.ofReal (k * (x ^ (k - 1) * (1 - x) ^ (p + 1 - 1))) := by
    intro x hx
    have hx' : downHeight k 1 (f x) = x := by
      unfold downHeight
      simp only [hf, one_mul, sub_sub_cancel, one_div]
      exact rpow_rpow_inv hx.1.le hk0.ne'
    have h0 : 0 ≤ k * x ^ (k - 1) := mul_nonneg hk0.le (rpow_nonneg hx.1.le _)
    rw [hx', abs_neg, abs_of_nonneg h0, ← ENNReal.ofReal_mul h0, add_sub_cancel_right, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioo e, setLIntegral_congr Ioo_ae_eq_Icc]
  have hc : ContinuousOn (fun x : ℝ => k * (x ^ (k - 1) * (1 - x) ^ (p + 1 - 1))) (Icc 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith)
    · exact (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx =>
      mul_nonneg hk0.le (mul_nonneg (rpow_nonneg hx.1 _) (rpow_nonneg (by linarith [hx.2]) _)))),
    integral_const_mul]
  rfl

/-- **Fresnel coin, transmission side:** `∫₀¹ 1{c ≥ F} dc = 1 - F`. -/
theorem lintegral_coinT {F : ℝ} (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    ∫⁻ c in Ioo (0 : ℝ) 1, (Ici F).indicator (fun _ => (1 : ℝ≥0∞)) c = ENNReal.ofReal (1 - F) := by
  rw [lintegral_indicator measurableSet_Ici, setLIntegral_const, Measure.restrict_apply measurableSet_Ici,
    one_mul]
  refine le_antisymm ?_ ?_
  · calc volume (Ici F ∩ Ioo (0 : ℝ) 1) ≤ volume (Ico F 1) := measure_mono fun c hc => ⟨hc.1, hc.2.2⟩
      _ = ENNReal.ofReal (1 - F) := Real.volume_Ico
  · calc ENNReal.ofReal (1 - F) = volume (Ioo F 1) := Real.volume_Ioo.symm
      _ ≤ volume (Ici F ∩ Ioo (0 : ℝ) 1) :=
          measure_mono fun c hc => ⟨hc.1.le, lt_of_le_of_lt h0 hc.1, hc.2⟩

/-- The transmission event for the normal `q`: the coin refracts (`c ≥ F`), the ray exists and points down,
and it escapes from the mirrored height (`r' ≤ (1 - x)^{Λₒ}`). -/
noncomputable def evT (Fr : ℝ → ℝ) (η a vx vy vz : ℝ) (q : ℝ × ℝ) (r c r' : ℝ) : ℝ≥0∞ :=
  (Ici (Fr (vdotn vx vy vz q))).indicator (fun _ => (1 : ℝ≥0∞)) c *
    (if 0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0 then
      (Iic ((1 - downHeight (1 + lam a vz) 1 r) ^ lam a (-tZ η vx vy vz q.1 q.2))).indicator
        (fun _ => (1 : ℝ≥0∞)) r'
     else 0)

/-- The transmission weight of a normal. -/
noncomputable def Gt (Fr : ℝ → ℝ) (η a vx vy vz : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0 then
    ENNReal.ofReal (1 - Fr (vdotn vx vy vz q)) *
      ENNReal.ofReal ((1 + lam a vz) * betaR (1 + lam a vz) (lam a (-tZ η vx vy vz q.1 q.2) + 1))
  else 0

theorem inner_trans {Fr : ℝ → ℝ} (hF0 : ∀ t, 0 ≤ Fr t) (hF1 : ∀ t, Fr t ≤ 1) {η a vx vy vz : ℝ}
    (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1) {q : ℝ × ℝ}
    (hq : 0 < 1 - q.1 * q.1 - q.2 * q.2) (g : ℝ≥0∞) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1, ∫⁻ r' in Ioo (0 : ℝ) 1,
        evT Fr η a vx vy vz q r c r' * g = Gt Fr η a vx vy vz q * g := by
  have hz1 : vz ≤ 1 := by nlinarith [mul_self_nonneg vx, mul_self_nonneg vy]
  unfold evT Gt
  by_cases hc : 0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0
  · simp only [if_pos hc]
    have hl : 0 < -tZ η vx vy vz q.1 q.2 := neg_pos.2 hc.2
    have hl1 : -tZ η vx vy vz q.1 q.2 ≤ 1 := by
      have := refract_unit hv hq hc.1.le
      nlinarith [sq_nonneg (tX η vx vy vz q.1 q.2), sq_nonneg (tY η vx vy vz q.1 q.2)]
    have hΛ := lam_nonneg ha hl hl1
    have hΛz := lam_nonneg ha hz hz1
    set F := Fr (vdotn vx vy vz q) with hFdef
    set p := lam a (-tZ η vx vy vz q.1 q.2) with hp
    have hk : 1 ≤ 1 + lam a vz := by linarith
    have step : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫⁻ c in Ioo (0 : ℝ) 1, ∫⁻ r' in Ioo (0 : ℝ) 1,
          (Ici F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (Iic ((1 - downHeight (1 + lam a vz) 1 r) ^ p)).indicator (fun _ => (1 : ℝ≥0∞)) r' * g =
        ENNReal.ofReal (1 - F) * (g * ENNReal.ofReal ((1 - downHeight (1 + lam a vz) 1 r) ^ p)) := by
      intro r hr
      have hx := downHeight_mem (k := 1 + lam a vz) (u := 1) (by linarith) zero_le_one hr.1.le hr.2.le
      have h1x : 0 ≤ 1 - downHeight (1 + lam a vz) 1 r := by linarith [hx.2]
      have hy0 : 0 ≤ (1 - downHeight (1 + lam a vz) 1 r) ^ p := rpow_nonneg h1x _
      have hy1 : (1 - downHeight (1 + lam a vz) 1 r) ^ p ≤ 1 := rpow_le_one h1x (by linarith [hx.1]) hΛ
      have inner : ∀ c : ℝ, ∫⁻ r' in Ioo (0 : ℝ) 1, (Ici F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (Iic ((1 - downHeight (1 + lam a vz) 1 r) ^ p)).indicator (fun _ => (1 : ℝ≥0∞)) r' * g =
          (Ici F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (g * ENNReal.ofReal ((1 - downHeight (1 + lam a vz) 1 r) ^ p)) := by
        intro c
        have e : ∀ r' : ℝ, (Ici F).indicator (fun _ => (1 : ℝ≥0∞)) c *
            (Iic ((1 - downHeight (1 + lam a vz) 1 r) ^ p)).indicator (fun _ => (1 : ℝ≥0∞)) r' * g =
            ((Ici F).indicator (fun _ => (1 : ℝ≥0∞)) c * g) *
              (Iic ((1 - downHeight (1 + lam a vz) 1 r) ^ p)).indicator (fun _ => (1 : ℝ≥0∞)) r' :=
          fun r' => mul_right_comm _ _ _
        simp only [e]
        rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Iic), lintegral_escape hy0 hy1]
        ring
      simp only [inner]
      rw [lintegral_mul_const _ (measurable_const.indicator measurableSet_Ici), lintegral_coinT (hF0 _) (hF1 _)]
    have hmeas : Measurable fun r : ℝ => ENNReal.ofReal ((1 - downHeight (1 + lam a vz) 1 r) ^ p) := by
      unfold downHeight; fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ioo step, lintegral_const_mul _ (hmeas.const_mul g),
      lintegral_const_mul _ hmeas, trans_exit hk hΛ]
    ring
  · simp [hc]

theorem measurable_tZ (η a b c₀ : ℝ) : Measurable fun p : ℝ × ℝ => tZ η a b c₀ p.1 p.2 := by
  have hN : Measurable fun p : ℝ × ℝ => Nz p.1 p.2 := measurable_Nz_comp (f := id) measurable_id
  have ht : Measurable fun p : ℝ × ℝ => tdot a b c₀ p.1 p.2 := by unfold tdot; fun_prop
  have hk : Measurable fun p : ℝ × ℝ => kk η a b c₀ p.1 p.2 := by unfold kk; fun_prop
  have hc : Measurable fun p : ℝ × ℝ => Real.sqrt (kk η a b c₀ p.1 p.2) :=
    Real.continuous_sqrt.measurable.comp hk
  unfold tZ mm
  fun_prop

theorem measurable_kk (η a b c₀ : ℝ) : Measurable fun p : ℝ × ℝ => kk η a b c₀ p.1 p.2 := by
  have hN : Measurable fun p : ℝ × ℝ => Nz p.1 p.2 := measurable_Nz_comp (f := id) measurable_id
  have ht : Measurable fun p : ℝ × ℝ => tdot a b c₀ p.1 p.2 := by unfold tdot; fun_prop
  unfold kk; fun_prop

theorem measurable_Gt {Fr : ℝ → ℝ} (hFr : Measurable Fr) (η a vx vy vz : ℝ) :
    Measurable (Gt Fr η a vx vy vz) := by
  have hz := measurable_tZ η vx vy vz
  unfold Gt
  refine Measurable.ite ((measurableSet_lt measurable_const (measurable_kk η vx vy vz)).inter
    (measurableSet_lt hz measurable_const)) ?_ measurable_const
  have h1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (1 - Fr (vdotn vx vy vz q)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (hFr.comp (measurable_vdotn vx vy vz)))
  have hl : Measurable fun q : ℝ × ℝ => lam a (-tZ η vx vy vz q.1 q.2) + 1 := by
    unfold lam smithL; fun_prop
  have h2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal
      ((1 + lam a vz) * betaR (1 + lam a vz) (lam a (-tZ η vx vy vz q.1 q.2) + 1)) :=
    ENNReal.measurable_ofReal.comp (((measurable_betaR _).comp hl).const_mul _)
  exact h1.mul h2

/-- **The first bounce, transmission side.** For every measurable test function `h` of the outgoing direction
(disk coordinates of the refracted `T`), the expectation over the five draws equals the integral over the visible
normals of `vndfXY · (1 - F) · (1 + Λᵢ) B(1 + Λᵢ, 1 + Λₒ) · h(T)`. -/
theorem transmission_law {Fr : ℝ → ℝ} (hFr : Measurable Fr) (hF0 : ∀ t, 0 ≤ Fr t) (hF1 : ∀ t, Fr t ≤ 1)
    {η a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1)
    (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1,
        ∫⁻ r' in Ioo (0 : ℝ) 1,
        evT Fr η a vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1)) r c r' *
          h (refractMap η vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1))) =
      ∫⁻ q in Sv vx vy vz, ENNReal.ofReal (vndfXY a vx vy vz q) *
        (Gt Fr η a vx vy vz q * h (refractMap η vx vy vz q)) := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hC : 0 < vz / Wv a vx vy vz := div_pos hz hW
  have hC1 : vz / Wv a vx vy vz ≤ 1 := by
    rw [div_le_one hW]; nlinarith [Wv_sq (vx := vx) (vy := vy) ha hz, mul_self_nonneg vx, mul_self_nonneg vy,
      mul_pos ha ha]
  have hR : Measurable (refractMap η vx vy vz) := by
    have hN : Measurable fun p : ℝ × ℝ => Nz p.1 p.2 := measurable_Nz_comp (f := id) measurable_id
    have ht : Measurable fun p : ℝ × ℝ => tdot vx vy vz p.1 p.2 := by unfold tdot; fun_prop
    have hc : Measurable fun p : ℝ × ℝ => Real.sqrt (kk η vx vy vz p.1 p.2) :=
      Real.continuous_sqrt.measurable.comp (measurable_kk η vx vy vz)
    unfold refractMap tX tY mm; fun_prop
  have hf : Measurable fun q => Gt Fr η a vx vy vz q * h (refractMap η vx vy vz q) :=
    (measurable_Gt hFr η a vx vy vz).mul (hh.comp hR)
  have hcongr : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1, ∫⁻ r' in Ioo (0 : ℝ) 1,
        evT Fr η a vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1)) r c r' *
          h (refractMap η vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1))) =
      Gpm (fun q => (fun q => Gt Fr η a vx vy vz q * h (refractMap η vx vy vz q))
            (stretchMap a (hvp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) q)))
          (fun q => (fun q => Gt Fr η a vx vy vz q * h (refractMap η vx vy vz q))
            (stretchMap a (hvm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) q)))
          (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1) := by
    intro p hp
    have hp1 := hp.1.1; have hp2 := hp.1.2; have hp3 := hp.2.1; have hp4 := hp.2.2
    set C := vz / Wv a vx vy vz
    have hz0 : 1 - (1 + C) * p.2 ≠ -C := by intro h; nlinarith
    have hzm : -1 < 1 - (1 + C) * p.2 := by nlinarith
    have hz1 : 1 - (1 + C) * p.2 < 1 := by nlinarith
    have hq := samp_mem ha hz hv hz0 hzm hz1 (φ := 2 * π * p.1)
    rw [inner_trans hF0 hF1 ha hz hv hq]
    unfold Gpm samp
    split_ifs <;> rfl
  rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcongr,
    vndf_law_support ha hz _ hf]

/-- Only the normals in `Sr` contribute. -/
theorem lintegral_Sv_eq_Sr (η vx vy vz : ℝ) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : ∀ q, (0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0) ∨ f q = 0) :
    ∫⁻ q in Sv vx vy vz, f q = ∫⁻ q in Sr η vx vy vz, f q := by
  have hmS : MeasurableSet (Sv vx vy vz) := by
    unfold Sv
    have hn : Measurable fun q : ℝ × ℝ => Nz q.1 q.2 := measurable_Nz_comp (f := id) measurable_id
    exact (measurableSet_lt measurable_const (by fun_prop :
        Measurable fun q : ℝ × ℝ => 1 - q.1 * q.1 - q.2 * q.2)).inter
      (measurableSet_lt measurable_const (by fun_prop :
        Measurable fun q : ℝ × ℝ => vx * q.1 + vy * q.2 + vz * Nz q.1 q.2))
  have hsub : ∀ q, q ∈ Sr η vx vy vz ↔
      q ∈ Sv vx vy vz ∧ (0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0) := by
    intro q
    unfold Sr Sv tdot
    simp only [mem_setOf_eq]
    tauto
  rw [← lintegral_indicator hmS, ← lintegral_indicator (measurableSet_Sr η vx vy vz)]
  congr 1
  ext q
  by_cases hq : q ∈ Sv vx vy vz
  · by_cases hc : 0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0
    · have : q ∈ Sr η vx vy vz := (hsub q).2 ⟨hq, hc⟩
      simp [indicator, hq, this]
    · have : q ∉ Sr η vx vy vz := fun h => hc ((hsub q).1 h).2
      have h0 : f q = 0 := (hf q).resolve_left hc
      simp [indicator, hq, this, h0]
  · have : q ∉ Sr η vx vy vz := fun h => hq ((hsub q).1 h).1
    simp [indicator, hq, this]

/-- The generalized half-vector of the view and the outgoing direction `ω = (c, -√(1 - |c|²))`. -/
noncomputable def hvT (σ η vx vy vz : ℝ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (σ * (c.1 + η * vx) / Real.sqrt ((c.1 + η * vx) ^ 2 + (c.2 + η * vy) ^ 2 + (-Nz c.1 c.2 + η * vz) ^ 2),
   σ * (c.2 + η * vy) / Real.sqrt ((c.1 + η * vx) ^ 2 + (c.2 + η * vy) ^ 2 + (-Nz c.1 c.2 + η * vz) ^ 2))

/-- **The transmission lobe in disk coordinates of `ω`:** `D(n) (1 - F) B (v·n) √k / (v_z m² |ω_z|)`. -/
noncomputable def lobeT (Fr : ℝ → ℝ) (σ η a vx vy vz : ℝ) (c : ℝ × ℝ) : ℝ :=
  ggxD a a (hvT σ η vx vy vz c).1 (hvT σ η vx vy vz c).2
      (Nz (hvT σ η vx vy vz c).1 (hvT σ η vx vy vz c).2) *
    (1 - Fr (vdotn vx vy vz (hvT σ η vx vy vz c))) * betaR (1 + lam a vz) (lam a (Nz c.1 c.2) + 1) *
    vdotn vx vy vz (hvT σ η vx vy vz c) *
    Real.sqrt (kk η vx vy vz (hvT σ η vx vy vz c).1 (hvT σ η vx vy vz c).2) /
    (vz * mm η vx vy vz (hvT σ η vx vy vz c).1 (hvT σ η vx vy vz c).2 ^ 2 * Nz c.1 c.2)

/-- On `Sr`: the half-vector of `T(n)` is `n`, and `√(1 - |T_{x,y}|²) = -T_z`. -/
theorem hvT_refract {σ η vx vy vz : ℝ} (hη : 0 < η) (hσ : σ ^ 2 = 1) (hση : 0 < σ * (η - 1))
    (hv : vx * vx + vy * vy + vz * vz = 1) {x y : ℝ} (hp : (x, y) ∈ Sr η vx vy vz) :
    Nz (tX η vx vy vz x y) (tY η vx vy vz x y) = -tZ η vx vy vz x y ∧
      hvT σ η vx vy vz (refractMap η vx vy vz (x, y)) = (x, y) := by
  obtain ⟨hd, ht, hk, hz⟩ := hp
  simp only [] at hd ht hk hz
  have u := refract_unit hv hd hk.le
  have hm := sigma_mm_pos hη hσ hση ht hk
  have hNz : Nz (tX η vx vy vz x y) (tY η vx vy vz x y) = -tZ η vx vy vz x y := by
    unfold Nz
    rw [show 1 - tX η vx vy vz x y * tX η vx vy vz x y - tY η vx vy vz x y * tY η vx vy vz x y =
      (-tZ η vx vy vz x y) * (-tZ η vx vy vz x y) by nlinarith]
    exact Real.sqrt_mul_self (by linarith)
  refine ⟨hNz, ?_⟩
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have wx : tX η vx vy vz x y + η * vx = mm η vx vy vz x y * x := by unfold tX; ring
  have wy : tY η vx vy vz x y + η * vy = mm η vx vy vz x y * y := by unfold tY; ring
  have wz : tZ η vx vy vz x y + η * vz = mm η vx vy vz x y * Nz x y := by unfold tZ; ring
  have hL : Real.sqrt ((tX η vx vy vz x y + η * vx) ^ 2 + (tY η vx vy vz x y + η * vy) ^ 2 +
      (tZ η vx vy vz x y + η * vz) ^ 2) = σ * mm η vx vy vz x y := by
    rw [wx, wy, wz]
    have e : (mm η vx vy vz x y * x) ^ 2 + (mm η vx vy vz x y * y) ^ 2 + (mm η vx vy vz x y * Nz x y) ^ 2 =
        (σ * mm η vx vy vz x y) ^ 2 := by
      have h1 : x * x + y * y + Nz x y * Nz x y = 1 := by linarith
      linear_combination (mm η vx vy vz x y ^ 2) * h1 - (mm η vx vy vz x y ^ 2) * hσ
    rw [e, Real.sqrt_sq hm.le]
  have hm0 : mm η vx vy vz x y ≠ 0 := by
    intro h; rw [h, mul_zero] at hm; exact lt_irrefl _ hm
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  unfold hvT refractMap
  simp only [hNz, neg_neg]
  rw [hL, wx, wy]
  exact Prod.ext (by field_simp) (by field_simp)

/-- **Pointwise:** the weight of the normal equals the lobe at `T(n)` times the Jacobian. -/
theorem pt_trans {Fr : ℝ → ℝ} (hF1 : ∀ t, Fr t ≤ 1) {σ η a vx vy vz : ℝ} (hη : 0 < η) (hσ : σ ^ 2 = 1)
    (hση : 0 < σ * (η - 1)) (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1)
    (h : ℝ × ℝ → ℝ≥0∞) {x y : ℝ} (hp : (x, y) ∈ Sr η vx vy vz) :
    ENNReal.ofReal (vndfXY a vx vy vz (x, y)) * (Gt Fr η a vx vy vz (x, y) * h (refractMap η vx vy vz (x, y))) =
      ENNReal.ofReal (mm η vx vy vz x y ^ 2 * (-tZ η vx vy vz x y) /
          (Nz x y * Real.sqrt (kk η vx vy vz x y))) *
        (ENNReal.ofReal (lobeT Fr σ η a vx vy vz (refractMap η vx vy vz (x, y))) *
          h (refractMap η vx vy vz (x, y))) := by
  obtain ⟨hNz, hout⟩ := hvT_refract hη hσ hση hv hp
  obtain ⟨hd, ht, hk, htz⟩ := hp
  simp only [] at hd ht hk htz
  have hm := sigma_mm_pos hη hσ hση ht hk
  have hm0 : mm η vx vy vz x y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact lt_irrefl _ hm
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hc : 0 < Real.sqrt (kk η vx vy vz x y) := Real.sqrt_pos.2 hk
  have hz1 : vz ≤ 1 := by nlinarith [mul_self_nonneg vx, mul_self_nonneg vy]
  have hΛ := lam_nonneg ha hz hz1
  have hG1 := smithG1_eq_lam ha hz hz1
  have hvn := vndfXY_eq ha hz hv (x, y) hd
  have htz' : 0 < -tZ η vx vy vz x y := neg_pos.2 htz
  have hvdot : vdotn vx vy vz (x, y) = tdot vx vy vz x y := rfl
  set B := betaR (1 + lam a vz) (lam a (-tZ η vx vy vz x y) + 1) with hB
  have hB0 : 0 ≤ B := betaR_nonneg _ _
  have hF : 0 ≤ 1 - Fr (tdot vx vy vz x y) := by linarith [hF1 (tdot vx vy vz x y)]
  have hlob : lobeT Fr σ η a vx vy vz (refractMap η vx vy vz (x, y)) =
      ggxD a a x y (Nz x y) * (1 - Fr (tdot vx vy vz x y)) * B * tdot vx vy vz x y *
        Real.sqrt (kk η vx vy vz x y) / (vz * mm η vx vy vz x y ^ 2 * (-tZ η vx vy vz x y)) := by
    unfold lobeT
    rw [hout]
    have : Nz (refractMap η vx vy vz (x, y)).1 (refractMap η vx vy vz (x, y)).2 = -tZ η vx vy vz x y := hNz
    rw [this, hvdot]
  have hgt : Gt Fr η a vx vy vz (x, y) =
      ENNReal.ofReal (1 - Fr (tdot vx vy vz x y)) * ENNReal.ofReal ((1 + lam a vz) * B) := by
    unfold Gt; rw [if_pos ⟨hk, htz⟩]; rfl
  have hR : 0 ≤ (1 + lam a vz) * B := mul_nonneg (by linarith) hB0
  have hJ : 0 ≤ mm η vx vy vz x y ^ 2 * (-tZ η vx vy vz x y) / (Nz x y * Real.sqrt (kk η vx vy vz x y)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) htz'.le) (mul_pos hN hc).le
  have hreal : vndfXY a vx vy vz (x, y) * (1 - Fr (tdot vx vy vz x y)) * ((1 + lam a vz) * B) =
      mm η vx vy vz x y ^ 2 * (-tZ η vx vy vz x y) / (Nz x y * Real.sqrt (kk η vx vy vz x y)) *
        lobeT Fr σ η a vx vy vz (refractMap η vx vy vz (x, y)) := by
    rw [hlob, hvn, hG1]
    have hvx : vx * (x, y).1 + vy * (x, y).2 + vz * Nz (x, y).1 (x, y).2 = tdot vx vy vz x y := rfl
    simp only [hvx]
    have h1 : (1 + lam a vz) ≠ 0 := by linarith
    have h2 : tZ η vx vy vz x y ≠ 0 := htz.ne
    field_simp
  rw [hgt]
  have e1 : ENNReal.ofReal (vndfXY a vx vy vz (x, y) * (1 - Fr (tdot vx vy vz x y)) * ((1 + lam a vz) * B)) =
      ENNReal.ofReal (vndfXY a vx vy vz (x, y)) * (ENNReal.ofReal (1 - Fr (tdot vx vy vz x y)) *
        ENNReal.ofReal ((1 + lam a vz) * B)) := by
    rw [ENNReal.ofReal_mul' hR, ENNReal.ofReal_mul' hF, mul_assoc]
  calc ENNReal.ofReal (vndfXY a vx vy vz (x, y)) *
        (ENNReal.ofReal (1 - Fr (tdot vx vy vz x y)) * ENNReal.ofReal ((1 + lam a vz) * B) *
          h (refractMap η vx vy vz (x, y)))
      = ENNReal.ofReal (vndfXY a vx vy vz (x, y) * (1 - Fr (tdot vx vy vz x y)) * ((1 + lam a vz) * B)) *
          h (refractMap η vx vy vz (x, y)) := by rw [e1]; ring
    _ = ENNReal.ofReal (mm η vx vy vz x y ^ 2 * (-tZ η vx vy vz x y) /
            (Nz x y * Real.sqrt (kk η vx vy vz x y)) *
          lobeT Fr σ η a vx vy vz (refractMap η vx vy vz (x, y))) * h (refractMap η vx vy vz (x, y)) := by
        rw [hreal]
    _ = _ := by rw [ENNReal.ofReal_mul hJ]; ring

/-- **The first bounce has the Smith transmission lobe.** The expectation of `h(ω)` over the five draws on the
event "refract, point down, escape" is the integral of `lobeT · h` over the image `refractMap '' Sr`
(described by `image_Sr`), in disk coordinates of `ω`. -/
theorem transmission_btdf {Fr : ℝ → ℝ} (hFr : Measurable Fr) (hF0 : ∀ t, 0 ≤ Fr t) (hF1 : ∀ t, Fr t ≤ 1)
    {σ η a vx vy vz : ℝ} (hη : 0 < η) (hη1 : η ≠ 1) (hσ : σ ^ 2 = 1) (hση : 0 < σ * (η - 1)) (ha : 0 < a)
    (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1) (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ c in Ioo (0 : ℝ) 1,
        ∫⁻ r' in Ioo (0 : ℝ) 1,
        evT Fr η a vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1)) r c r' *
          h (refractMap η vx vy vz (samp a vx vy vz (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1))) =
      ∫⁻ c in refractMap η vx vy vz '' Sr η vx vy vz, ENNReal.ofReal (lobeT Fr σ η a vx vy vz c) * h c := by
  rw [transmission_law hFr hF0 hF1 ha hz hv h hh]
  have hge : ∀ q, (0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0) ∨
      ENNReal.ofReal (vndfXY a vx vy vz q) * (Gt Fr η a vx vy vz q * h (refractMap η vx vy vz q)) = 0 := by
    intro q
    by_cases hl : 0 < kk η vx vy vz q.1 q.2 ∧ tZ η vx vy vz q.1 q.2 < 0
    · exact Or.inl hl
    · right; simp [Gt, hl]
  rw [lintegral_Sv_eq_Sr η vx vy vz _ hge]
  have hpt : ∀ q ∈ Sr η vx vy vz,
      ENNReal.ofReal (vndfXY a vx vy vz q) * (Gt Fr η a vx vy vz q * h (refractMap η vx vy vz q)) =
        ENNReal.ofReal (mm η vx vy vz q.1 q.2 ^ 2 * (-tZ η vx vy vz q.1 q.2) /
            (Nz q.1 q.2 * Real.sqrt (kk η vx vy vz q.1 q.2))) *
          (ENNReal.ofReal (lobeT Fr σ η a vx vy vz (refractMap η vx vy vz q)) *
            h (refractMap η vx vy vz q)) := by
    intro q hq
    obtain ⟨x, y⟩ := q
    exact pt_trans hF1 hη hσ hση ha hz hv h hq
  rw [setLIntegral_congr_fun (measurableSet_Sr η vx vy vz) hpt]
  exact (lchange_refract hη hη1 hv (fun c => ENNReal.ofReal (lobeT Fr σ η a vx vy vz c) * h c)).symm

/-- **Reciprocity of the transmission lobe.** Take a refracting normal `n` of the view `v`, with `ω = T(n)`.
From the other side (mirrored frame) the view is `v' = (T_x, T_y, -T_z)`, the index `1/η`, and the outgoing
direction has disk coordinates `v_{x,y}`; its lobe is `η²` times the forward one. -/
theorem lobeT_reciprocal {Fr Fr' : ℝ → ℝ} {σ η a vx vy vz : ℝ} (hη : 0 < η) (hσ : σ ^ 2 = 1)
    (hση : 0 < σ * (η - 1)) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1) {x y : ℝ}
    (hp : (x, y) ∈ Sr η vx vy vz)
    (hF : Fr' (Real.sqrt (kk η vx vy vz x y)) = Fr (tdot vx vy vz x y)) :
    lobeT Fr' (-σ) (1 / η) a (tX η vx vy vz x y) (tY η vx vy vz x y) (-tZ η vx vy vz x y) (vx, vy) =
      η ^ 2 * lobeT Fr σ η a vx vy vz (refractMap η vx vy vz (x, y)) := by
  obtain ⟨hNz, hout⟩ := hvT_refract hη hσ hση hv hp
  obtain ⟨hd, ht, hk, htz⟩ := hp
  simp only [] at hd ht hk htz
  have hm := sigma_mm_pos hη hσ hση ht hk
  have hm0 : mm η vx vy vz x y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact lt_irrefl _ hm
  have hη0 : η ≠ 0 := hη.ne'
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hc : 0 < Real.sqrt (kk η vx vy vz x y) := Real.sqrt_pos.2 hk
  have hvz : Nz vx vy = vz := Nz_of_unit hz hv
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have wz : tZ η vx vy vz x y = mm η vx vy vz x y * Nz x y - η * vz := rfl
  have wx : tX η vx vy vz x y = mm η vx vy vz x y * x - η * vx := rfl
  have wy : tY η vx vy vz x y = mm η vx vy vz x y * y - η * vy := rfl
  -- the reverse half-vector is the mirrored normal
  have hL : Real.sqrt ((vx + 1 / η * tX η vx vy vz x y) ^ 2 + (vy + 1 / η * tY η vx vy vz x y) ^ 2 +
      (-Nz vx vy + 1 / η * -tZ η vx vy vz x y) ^ 2) = σ * mm η vx vy vz x y / η := by
    have e : (vx + 1 / η * tX η vx vy vz x y) ^ 2 + (vy + 1 / η * tY η vx vy vz x y) ^ 2 +
        (-Nz vx vy + 1 / η * -tZ η vx vy vz x y) ^ 2 = (σ * mm η vx vy vz x y / η) ^ 2 := by
      rw [hvz, wx, wy, wz]
      have h1 : x * x + y * y + Nz x y * Nz x y = 1 := by linarith
      have e1 : vx + 1 / η * (mm η vx vy vz x y * x - η * vx) = mm η vx vy vz x y * x / η := by
        field_simp; ring
      have e2 : vy + 1 / η * (mm η vx vy vz x y * y - η * vy) = mm η vx vy vz x y * y / η := by
        field_simp; ring
      have e3 : -vz + 1 / η * -(mm η vx vy vz x y * Nz x y - η * vz) =
          -(mm η vx vy vz x y * Nz x y) / η := by
        field_simp; ring
      rw [e1, e2, e3]
      field_simp
      linear_combination h1 - hσ
    rw [e, Real.sqrt_sq (div_pos hm hη).le]
  have hn : hvT (-σ) (1 / η) (tX η vx vy vz x y) (tY η vx vy vz x y) (-tZ η vx vy vz x y) (vx, vy) =
      (-x, -y) := by
    unfold hvT
    simp only []
    rw [hL]
    refine Prod.ext ?_ ?_
    · simp only []
      rw [wx]; field_simp; ring
    · simp only []
      rw [wy]; field_simp; ring
  have hNn : Nz (-x) (-y) = Nz x y := by unfold Nz; rw [neg_mul_neg, neg_mul_neg]
  have hD : ggxD a a (-x) (-y) (Nz x y) = ggxD a a x y (Nz x y) := by
    unfold ggxD; rw [neg_div, neg_div, neg_sq, neg_sq]
  have hdot := refract_dot (η := η) (a := vx) (b := vy) (c₀ := vz) hd
  have ht' : vdotn (tX η vx vy vz x y) (tY η vx vy vz x y) (-tZ η vx vy vz x y) (-x, -y) =
      Real.sqrt (kk η vx vy vz x y) := by
    unfold vdotn
    simp only [hNn]
    linear_combination (-1 : ℝ) * hdot
  have htd' : tdot (tX η vx vy vz x y) (tY η vx vy vz x y) (-tZ η vx vy vz x y) (-x) (-y) =
      Real.sqrt (kk η vx vy vz x y) := by
    rw [← ht']; rfl
  have hk' : kk (1 / η) (tX η vx vy vz x y) (tY η vx vy vz x y) (-tZ η vx vy vz x y) (-x) (-y) =
      tdot vx vy vz x y ^ 2 := by
    have hcs : Real.sqrt (kk η vx vy vz x y) ^ 2 = 1 - η ^ 2 * (1 - tdot vx vy vz x y ^ 2) := by
      rw [Real.sq_sqrt hk.le]; rfl
    unfold kk at htd' hcs ⊢
    rw [htd', hcs]
    field_simp
    ring
  have hsq' : Real.sqrt (kk (1 / η) (tX η vx vy vz x y) (tY η vx vy vz x y) (-tZ η vx vy vz x y)
      (-x) (-y)) = tdot vx vy vz x y := by rw [hk', Real.sqrt_sq ht.le]
  have hmm' : mm (1 / η) (tX η vx vy vz x y) (tY η vx vy vz x y) (-tZ η vx vy vz x y) (-x) (-y) =
      -mm η vx vy vz x y / η := by
    have hmm : mm η vx vy vz x y = η * tdot vx vy vz x y - Real.sqrt (kk η vx vy vz x y) := rfl
    unfold mm at hmm ⊢
    rw [hsq', htd']
    field_simp
    ring
  have hfwd : lobeT Fr σ η a vx vy vz (refractMap η vx vy vz (x, y)) =
      ggxD a a x y (Nz x y) * (1 - Fr (tdot vx vy vz x y)) *
        betaR (1 + lam a vz) (lam a (-tZ η vx vy vz x y) + 1) * tdot vx vy vz x y *
        Real.sqrt (kk η vx vy vz x y) / (vz * mm η vx vy vz x y ^ 2 * (-tZ η vx vy vz x y)) := by
    unfold lobeT
    rw [hout]
    have : Nz (refractMap η vx vy vz (x, y)).1 (refractMap η vx vy vz (x, y)).2 = -tZ η vx vy vz x y := hNz
    rw [this]
    rfl
  rw [hfwd]
  unfold lobeT
  rw [hn]
  simp only [hNn, hD, ht', hsq', hmm', hF, hvz]
  have hB : betaR (1 + lam a (-tZ η vx vy vz x y)) (lam a vz + 1) =
      betaR (1 + lam a vz) (lam a (-tZ η vx vy vz x y) + 1) := by
    rw [betaR_comm, add_comm (lam a vz), add_comm (lam a (-tZ η vx vy vz x y))]
  rw [hB]
  have htz0 : -tZ η vx vy vz x y ≠ 0 := by simpa using htz.ne
  generalize -tZ η vx vy vz x y = Z at htz0 ⊢
  field_simp

/-- **The exact Fresnel reflectance is reciprocal:** from the other side, at the refracted cosine and index `1/η`,
it has the same value. -/
theorem lbFresnel_reciprocal {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (hk : 0 < 1 - η ^ 2 * (1 - t ^ 2)) :
    lbFresnel (1 / η) (Real.sqrt (1 - η ^ 2 * (1 - t ^ 2))) = lbFresnel η t := by
  have hcs : Real.sqrt (1 - η ^ 2 * (1 - t ^ 2)) ^ 2 = 1 - η ^ 2 * (1 - t ^ 2) := Real.sq_sqrt hk.le
  have hc : 0 < Real.sqrt (1 - η ^ 2 * (1 - t ^ 2)) := Real.sqrt_pos.2 hk
  have e : 1 - (1 / η) ^ 2 * (1 - Real.sqrt (1 - η ^ 2 * (1 - t ^ 2)) ^ 2) = t ^ 2 := by
    rw [hcs]; field_simp; ring
  unfold lbFresnel
  rw [e, ite_eq_right (not_le.2 (pow_pos ht 2)), ite_eq_right (not_le.2 hk)]
  simp only [Real.sqrt_sq ht.le]
  generalize Real.sqrt (1 - η ^ 2 * (1 - t ^ 2)) = c at hc ⊢
  have h1 : 0 < η * t + c := add_pos (mul_pos hη ht) hc
  have h2 : 0 < t + η * c := add_pos ht (mul_pos hη hc)
  have ea : (1 / η * c - t) / (1 / η * c + t) = -((η * t - c) / (η * t + c)) := by
    have : 1 / η * c + t = (η * t + c) / η := by field_simp; ring
    have h3 : 1 / η * c - t = -(η * t - c) / η := by field_simp; ring
    rw [this, h3]; field_simp
  have eb : (c - 1 / η * t) / (c + 1 / η * t) = -((t - η * c) / (t + η * c)) := by
    have : c + 1 / η * t = (t + η * c) / η := by field_simp; ring
    have h3 : c - 1 / η * t = -(t - η * c) / η := by field_simp; ring
    rw [this, h3]; field_simp
  rw [ea, eb, neg_sq, neg_sq]

end MtlxSpec.LightBsdf.Transmit
