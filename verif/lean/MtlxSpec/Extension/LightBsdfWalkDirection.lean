import MtlxSpec.Extension.LightBsdfHalfBelow
import MtlxSpec.Extension.LightBsdfHalfSupport
import MtlxSpec.Extension.LightBsdfRefractPush

/-! EXT-SUPPORT: EXT-003 — the density of the direction the walk takes after a collision.

`vndf_support_any`: for a view above or below the horizon (`W + v_z > 0`), the sampled normal has the
visible-normal density on all normals facing the view. For a unit view `v`, and per solid angle
(`dq / |ω_z|` on each hemisphere in disk coordinates):

* `reflect_up`, `reflect_down`: the reflected direction has density `F · D(n) / (2 (W + v_z))`;
  `reflect_total`: the two hemispheres are all of the reflections.
* `refract_direction`: the refracted direction has density
  `(1 - F) · 2 D(n) (v·n) √k / ((W + v_z) m²)`, `m = η v·n - √k`, on either hemisphere (`e = ∓1`).

With `P = (W + v_z) / 2` these are `F D / (4 P)` and `(1 - F) D (v·n) √k / (P m²)`, the factors of
`reflect_vertex` and `refract_vertex`. Not here: refracted directions exactly on the horizon
(`t_z = 0`) are not shown to be a null set, and `η = 1`, where refraction goes straight through. -/

namespace MtlxSpec.LightBsdf.WalkDirection

open MeasureTheory Set Real Function
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfStretch MtlxSpec.LightBsdf.HalfChange
open MtlxSpec.LightBsdf.HalfDensity MtlxSpec.LightBsdf.HalfPush MtlxSpec.LightBsdf.HalfCap
open MtlxSpec.LightBsdf.HalfVndf MtlxSpec.LightBsdf.HalfSupport MtlxSpec.LightBsdf.HalfBelow
open MtlxSpec.LightBsdf.RefractJacobian MtlxSpec.LightBsdf.RefractPush

private theorem Wv_pos_any {a vx vy vz : ℝ} (hz : 0 < Wv a vx vy vz + vz) : 0 < Wv a vx vy vz := by
  have habs : |vz| ≤ Wv a vx vy vz := by
    unfold Wv
    rw [← Real.sqrt_mul_self_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg a)
      (add_nonneg (mul_self_nonneg vx) (mul_self_nonneg vy))))
  linarith [le_abs_self vz]

/-- The set `{c_z = 0, n·s > 0}` is null for every `s_z`. -/
private theorem cz_null (A B C : ℝ) :
    volume {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ cZ A B C p.1 p.2 = 0 ∧
      0 < tdot A B C p.1 p.2} = 0 := by
  rcases lt_or_ge 0 C with h | h
  · exact measure_mono_null (fun p hp => (⟨hp.1, hp.2.1⟩ : p ∈ {p : ℝ × ℝ |
      0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ cZ A B C p.1 p.2 = 0})) (Zc_null A B h)
  · refine measure_mono_null (fun p ⟨hd, hz, ht⟩ => ?_) (measure_empty (μ := volume))
    have hN : 0 < Nz p.1 p.2 := Real.sqrt_pos.2 hd
    have e : cZ A B C p.1 p.2 = 2 * tdot A B C p.1 p.2 * Nz p.1 p.2 - C := rfl
    have := mul_pos ht hN
    exfalso; linarith

/-- SPEC: MaterialX.PBRSpec.md L319-330. **The sampled normal on its support**, from either side:
`E[f(n)] = ∫_{v·n > 0} vndfXY · f`. -/
theorem vndf_support_any {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < Wv a vx vy vz + vz)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Gpm (fun q => f (stretchMap a (hvp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (fun q => f (stretchMap a (hvm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1) =
      ∫⁻ q in Sv vx vy vz, ENNReal.ofReal (vndfXY a vx vy vz q) * f q := by
  have hW := Wv_pos_any hz
  rw [vndf_law_any ha hz f hf]
  set F : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (vndfXY a vx vy vz q) * f q
  set As := a * vx / Wv a vx vy vz with hAs
  set Bs := a * vy / Wv a vx vy vz with hBs
  set Cs := vz / Wv a vx vy vz with hCs
  set Zc : Set (ℝ × ℝ) := {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ cZ As Bs Cs p.1 p.2 = 0 ∧
    0 < tdot As Bs Cs p.1 p.2} with hZc
  have htd : ∀ x y : ℝ, 0 < 1 - x * x - y * y → (0 < tdot As Bs Cs x y ↔
      0 < vx * (stretchMap a (x, y)).1 + vy * (stretchMap a (x, y)).2 +
        vz * Nz (stretchMap a (x, y)).1 (stretchMap a (x, y)).2) := by
    intro x y hd
    have hL := Lq_pos ha hd
    have e : tdot As Bs Cs x y = Lq a x y * (vx * (stretchMap a (x, y)).1 +
        vy * (stretchMap a (x, y)).2 +
        vz * Nz (stretchMap a (x, y)).1 (stretchMap a (x, y)).2) / Wv a vx vy vz := by
      rw [Nz_stretch ha hd]
      unfold tdot
      simp only [hAs, hBs, hCs, stretchMap, stretchX, stretchY]
      have := hW.ne'
      have := hL.ne'
      field_simp
    rw [e, div_pos_iff_of_pos_right hW, mul_pos_iff_of_pos_left hL]
  have hSv : Sv vx vy vz = stretchMap a '' Sp As Bs Cs ∪ stretchMap a '' Sm As Bs Cs ∪
      stretchMap a '' Zc := by
    rw [← image_union, ← image_union]
    ext q
    constructor
    · rintro ⟨hq, hv⟩
      obtain ⟨x, y⟩ := q
      obtain ⟨⟨x', y'⟩, hp, hpq⟩ := stretch_surj ha hq
      have ht : 0 < tdot As Bs Cs x' y' := by rw [htd _ _ hp, hpq]; exact hv
      refine ⟨(x', y'), ?_, hpq⟩
      rcases lt_trichotomy (cZ As Bs Cs x' y') 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hp, ht, h⟩)
      · exact Or.inr ⟨hp, h, ht⟩
      · exact Or.inl (Or.inl ⟨hp, ht, h⟩)
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      have : 0 < 1 - x * x - y * y ∧ 0 < tdot As Bs Cs x y := by
        rcases hp with (h | h) | h
        · exact ⟨h.1, h.2.1⟩
        · exact ⟨h.1, h.2.1⟩
        · exact ⟨h.1, h.2.2⟩
      exact ⟨stretch_mem ha this.1, (htd _ _ this.1).1 this.2⟩
  have hDk : ∀ S : Set (ℝ × ℝ), S ⊆ Dk → InjOn (stretchMap a) S :=
    fun S h => (stretch_injOn ha).mono h
  have hSp : Sp As Bs Cs ⊆ Dk := fun p hp => hp.1
  have hSm : Sm As Bs Cs ⊆ Dk := fun p hp => hp.1
  have hcont : ∀ S : Set (ℝ × ℝ), S ⊆ Dk → ContinuousOn (stretchMap a) S := fun S h p hp =>
    (stretchMap_differentiableAt ha (h hp)).continuousAt.continuousWithinAt
  have hmSm : MeasurableSet (stretchMap a '' Sm As Bs Cs) :=
    MeasurableSet.image_of_continuousOn_injOn (measurableSet_Sm _ _ _) (hcont _ hSm) (hDk _ hSm)
  have hdisj : Disjoint (stretchMap a '' Sp As Bs Cs) (stretchMap a '' Sm As Bs Cs) := by
    rw [disjoint_left]
    rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
    have := (stretch_injOn ha) (hSm hp') (hSp hp) hpp
    subst this
    exact absurd hp.2.2 (not_lt.2 hp'.2.2.le)
  have hZnull : volume (stretchMap a '' Zc) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun p hp => (stretchMap_differentiableAt ha hp.1).differentiableWithinAt) (cz_null _ _ _)
  rw [hSv, setLIntegral_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hZnull)),
    lintegral_union hmSm hdisj]

/-- SPEC: MaterialX.PBRSpec.md L319-330. For a unit view, `vndfXY = 2 D (v·n) / ((W + v_z) N)`. -/
theorem vndfXY_D {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < Wv a vx vy vz + vz) (q : ℝ × ℝ)
    (hq : 0 < 1 - q.1 * q.1 - q.2 * q.2) :
    vndfXY a vx vy vz q = 2 * MtlxSpec.ggxD a a q.1 q.2 (Nz q.1 q.2) *
      (vx * q.1 + vy * q.2 + vz * Nz q.1 q.2) / ((Wv a vx vy vz + vz) * Nz q.1 q.2) := by
  have hN : 0 < Nz q.1 q.2 := Real.sqrt_pos.2 hq
  have hNs : Nz q.1 q.2 * Nz q.1 q.2 = 1 - q.1 * q.1 - q.2 * q.2 := Real.mul_self_sqrt hq.le
  unfold vndfXY MtlxSpec.ggxD
  have h0 := hz.ne'
  generalize Nz q.1 q.2 = N at *
  generalize Wv a vx vy vz = W at *
  obtain ⟨x, y⟩ := q
  simp only [] at hNs ⊢
  have hden : 0 < a * a * N ^ 2 + (x * x + y * y) := by
    have := mul_pos (mul_pos ha ha) (pow_pos hN 2)
    nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have := hden.ne'
  have := pi_ne_zero
  have := ha.ne'
  have := hN.ne'
  field_simp
  ring

/-- SPEC: MaterialX.PBRSpec.md L319-330. Density of the reflected direction per solid angle, at the
normal `n`. -/
noncomputable def reflDens (Fr : ℝ → ℝ) (a vx vy vz : ℝ) (n : ℝ × ℝ) : ℝ :=
  Fr (vx * n.1 + vy * n.2 + vz * Nz n.1 n.2) * MtlxSpec.ggxD a a n.1 n.2 (Nz n.1 n.2) /
    (2 * (Wv a vx vy vz + vz))

private theorem refl_point {Fr : ℝ → ℝ} (hF : ∀ t, 0 ≤ Fr t) {a vx vy vz x y c : ℝ} (ha : 0 < a)
    (hz : 0 < Wv a vx vy vz + vz) (hd : 0 < 1 - x * x - y * y) (ht : 0 < tdot vx vy vz x y)
    (hc : c ≠ 0) (g : ℝ≥0∞) :
    ENNReal.ofReal (4 * tdot vx vy vz x y * |c| / Nz x y) *
        (ENNReal.ofReal |c|⁻¹ * (ENNReal.ofReal (reflDens Fr a vx vy vz (x, y)) * g)) =
      ENNReal.ofReal (vndfXY a vx vy vz (x, y)) * (ENNReal.ofReal (Fr (tdot vx vy vz x y)) * g) := by
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hc' : 0 < |c| := abs_pos.2 hc
  have hv : 0 ≤ vndfXY a vx vy vz (x, y) := by
    rw [vndfXY_D ha hz (x, y) hd]
    have hD : 0 ≤ MtlxSpec.ggxD a a x y (Nz x y) := by unfold MtlxSpec.ggxD; positivity
    have : 0 ≤ vx * x + vy * y + vz * Nz x y := ht.le
    exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le hD) this) (mul_pos hz hN).le
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.le) hc'.le) hN.le),
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.le)
      hc'.le) hN.le) (inv_nonneg.2 hc'.le)), ← ENNReal.ofReal_mul hv]
  congr 2
  rw [vndfXY_D ha hz (x, y) hd]
  unfold reflDens
  simp only []
  have e : tdot vx vy vz x y = vx * x + vy * y + vz * Nz x y := rfl
  rw [e]
  have := hz.ne'
  have := hN.ne'
  have := hc'.ne'
  field_simp
  ring

/-- SPEC: MaterialX.PBRSpec.md L319-330. **Reflected directions of the upper hemisphere**, per solid
angle: density `F D / (2 (W + v_z))` at the half vector. -/
theorem reflect_up {Fr : ℝ → ℝ} (hF : ∀ t, 0 ≤ Fr t) {a vx vy vz : ℝ} (ha : 0 < a)
    (hz : 0 < Wv a vx vy vz + vz) (hv : vx * vx + vy * vy + vz * vz = 1) (h : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in reflectMap vx vy vz '' Sp vx vy vz,
        wCz q * (ENNReal.ofReal (reflDens Fr a vx vy vz (hvp vx vy vz q)) * h q) =
      ∫⁻ n in Sp vx vy vz, ENNReal.ofReal (vndfXY a vx vy vz n) *
        (ENNReal.ofReal (Fr (tdot vx vy vz n.1 n.2)) * h (reflectMap vx vy vz n)) := by
  rw [lchange_pos hv]
  refine setLIntegral_congr_fun (measurableSet_Sp _ _ _) fun p hp => ?_
  obtain ⟨x, y⟩ := p
  obtain ⟨hd, ht, hc⟩ := hp
  have hsq := sqrt_R_pos hv hd hc
  have hinv : hvp vx vy vz (reflectMap vx vy vz (x, y)) = (x, y) := by
    unfold hvp; simp only [reflectMap]; rw [hsq]; exact hv_R hd ht
  have hw : wCz (reflectMap vx vy vz (x, y)) = ENNReal.ofReal |cZ vx vy vz x y|⁻¹ := by
    unfold wCz; simp only [reflectMap]; rw [hsq, abs_of_pos hc]
  have := refl_point (Fr := Fr) hF ha hz hd ht hc.ne' (h (reflectMap vx vy vz (x, y)))
  rw [abs_of_pos hc] at this hw
  simp only []
  rw [hinv, hw]
  exact this

/-- SPEC: MaterialX.PBRSpec.md L319-330. **Reflected directions of the lower hemisphere.** -/
theorem reflect_down {Fr : ℝ → ℝ} (hF : ∀ t, 0 ≤ Fr t) {a vx vy vz : ℝ} (ha : 0 < a)
    (hz : 0 < Wv a vx vy vz + vz) (hv : vx * vx + vy * vy + vz * vz = 1) (h : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in reflectMap vx vy vz '' Sm vx vy vz,
        wCz q * (ENNReal.ofReal (reflDens Fr a vx vy vz (hvm vx vy vz q)) * h q) =
      ∫⁻ n in Sm vx vy vz, ENNReal.ofReal (vndfXY a vx vy vz n) *
        (ENNReal.ofReal (Fr (tdot vx vy vz n.1 n.2)) * h (reflectMap vx vy vz n)) := by
  rw [lchange_neg hv]
  refine setLIntegral_congr_fun (measurableSet_Sm _ _ _) fun p hp => ?_
  obtain ⟨x, y⟩ := p
  obtain ⟨hd, ht, hc⟩ := hp
  have hsq := sqrt_R_neg hv hd hc
  have hinv : hvm vx vy vz (reflectMap vx vy vz (x, y)) = (x, y) := by
    unfold hvm; simp only [reflectMap]; rw [hsq, neg_neg]; exact hv_R hd ht
  have hw : wCz (reflectMap vx vy vz (x, y)) = ENNReal.ofReal |cZ vx vy vz x y|⁻¹ := by
    unfold wCz; simp only [reflectMap]; rw [hsq, abs_of_neg hc]
  have := refl_point (Fr := Fr) hF ha hz hd ht hc.ne (h (reflectMap vx vy vz (x, y)))
  rw [abs_of_neg hc] at this hw
  have e : 4 * tdot vx vy vz x y * -cZ vx vy vz x y / Nz x y =
      -(4 * tdot vx vy vz x y * cZ vx vy vz x y / Nz x y) := by ring
  rw [e] at this
  simp only []
  rw [hinv, hw]
  exact this

/-- SPEC: MaterialX.PBRSpec.md L319-330. The two hemispheres are all reflections off normals that
face the view. -/
theorem reflect_total (vx vy vz : ℝ) (F : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ n in Sv vx vy vz, F n = (∫⁻ n in Sp vx vy vz, F n) + ∫⁻ n in Sm vx vy vz, F n := by
  set Zc : Set (ℝ × ℝ) := {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ cZ vx vy vz p.1 p.2 = 0 ∧
    0 < tdot vx vy vz p.1 p.2} with hZc
  have hS : Sv vx vy vz = Sp vx vy vz ∪ Sm vx vy vz ∪ Zc := by
    ext p
    constructor
    · rintro ⟨hd, ht⟩
      have ht' : 0 < tdot vx vy vz p.1 p.2 := ht
      rcases lt_trichotomy (cZ vx vy vz p.1 p.2) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hd, ht', h⟩)
      · exact Or.inr ⟨hd, h, ht'⟩
      · exact Or.inl (Or.inl ⟨hd, ht', h⟩)
    · rintro ((h | h) | h)
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.2⟩
  have hdisj : Disjoint (Sp vx vy vz) (Sm vx vy vz) := by
    rw [disjoint_left]
    exact fun p hp hm => absurd hp.2.2 (not_lt.2 hm.2.2.le)
  rw [hS, setLIntegral_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (cz_null _ _ _))),
    lintegral_union (measurableSet_Sm _ _ _) hdisj]

/-- Normals that face the view and refract it into the hemisphere `e t_z > 0`. -/
def Se (e η a b c₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < tdot a b c₀ p.1 p.2 ∧ 0 < kk η a b c₀ p.1 p.2 ∧
    0 < e * tZ η a b c₀ p.1 p.2}

private theorem measurableSet_Se (e η a b c₀ : ℝ) : MeasurableSet (Se e η a b c₀) := by
  have h1 : Measurable fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2 := by fun_prop
  have ht : Measurable fun p : ℝ × ℝ => tdot a b c₀ p.1 p.2 := measurable_tdot a b c₀
  have hk : Measurable fun p : ℝ × ℝ => kk η a b c₀ p.1 p.2 := by unfold kk tdot Nz; fun_prop
  have hz : Measurable fun p : ℝ × ℝ => e * tZ η a b c₀ p.1 p.2 := by
    unfold tZ mm kk tdot Nz; fun_prop
  exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt measurable_const ht).inter
    ((measurableSet_lt measurable_const hk).inter (measurableSet_lt measurable_const hz)))

private theorem injOn_Se {e η a b c₀ : ℝ} (he : e ^ 2 = 1) (hη : 0 < η) (hη1 : η ≠ 1)
    (hs : a * a + b * b + c₀ * c₀ = 1) : InjOn (refractMap η a b c₀) (Se e η a b c₀) := by
  rintro ⟨x, y⟩ ⟨hd, ht, hk, hz⟩ ⟨x', y'⟩ ⟨hd', ht', hk', hz'⟩ h
  simp only [] at hd ht hk hz hd' ht' hk' hz'
  obtain ⟨σ, hσ, hση⟩ := exists_sigma hη1
  have hX : tX η a b c₀ x y = tX η a b c₀ x' y' := congrArg Prod.fst h
  have hY : tY η a b c₀ x y = tY η a b c₀ x' y' := congrArg Prod.snd h
  have u := refract_unit hs hd hk.le
  have u' := refract_unit hs hd' hk'.le
  have hZ : tZ η a b c₀ x y = tZ η a b c₀ x' y' := by
    have hsq : (e * tZ η a b c₀ x y) ^ 2 = (e * tZ η a b c₀ x' y') ^ 2 := by
      rw [mul_pow, mul_pow, he]
      rw [hX, hY] at u; linarith
    have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    rw [abs_of_pos hz, abs_of_pos hz'] at this
    have he0 : e ≠ 0 := by rintro rfl; norm_num at he
    exact mul_left_cancel₀ he0 this
  have hm := sigma_mm_pos hη hσ hση ht hk
  have hm' := sigma_mm_pos hη hσ hση ht' hk'
  have e1 : mm η a b c₀ x y * x = mm η a b c₀ x' y' * x' := by unfold tX at hX; linarith
  have e2 : mm η a b c₀ x y * y = mm η a b c₀ x' y' * y' := by unfold tY at hY; linarith
  have e3 : mm η a b c₀ x y * Nz x y = mm η a b c₀ x' y' * Nz x' y' := by unfold tZ at hZ; linarith
  have hN2 : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have hN2' : Nz x' y' * Nz x' y' = 1 - x' * x' - y' * y' := Real.mul_self_sqrt hd'.le
  have hmm : mm η a b c₀ x y = mm η a b c₀ x' y' := by
    have h1 : x * x + y * y + Nz x y * Nz x y = 1 := by linarith
    have h1' : x' * x' + y' * y' + Nz x' y' * Nz x' y' = 1 := by linarith
    have hsq : mm η a b c₀ x y ^ 2 = mm η a b c₀ x' y' ^ 2 := by
      linear_combination (mm η a b c₀ x y * x + mm η a b c₀ x' y' * x') * e1 +
        (mm η a b c₀ x y * y + mm η a b c₀ x' y' * y') * e2 +
        (mm η a b c₀ x y * Nz x y + mm η a b c₀ x' y' * Nz x' y') * e3 -
        mm η a b c₀ x y ^ 2 * h1 + mm η a b c₀ x' y' ^ 2 * h1'
    have hsq' : (σ * mm η a b c₀ x y) ^ 2 = (σ * mm η a b c₀ x' y') ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
    have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq'
    rw [abs_of_pos hm, abs_of_pos hm'] at this
    have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
    exact mul_left_cancel₀ hσ0 this
  have hm0 : mm η a b c₀ x' y' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm'; exact lt_irrefl _ hm'
  rw [hmm] at e1 e2
  exact Prod.ext (mul_left_cancel₀ hm0 e1) (mul_left_cancel₀ hm0 e2)

/-- SPEC: MaterialX.PBRSpec.md L319-330. Density of the refracted direction per solid angle, at the
normal `n`. -/
noncomputable def refrDens (Fr : ℝ → ℝ) (η a vx vy vz : ℝ) (n : ℝ × ℝ) : ℝ :=
  (1 - Fr (vx * n.1 + vy * n.2 + vz * Nz n.1 n.2)) * 2 *
      MtlxSpec.ggxD a a n.1 n.2 (Nz n.1 n.2) * (vx * n.1 + vy * n.2 + vz * Nz n.1 n.2) *
      Real.sqrt (kk η vx vy vz n.1 n.2) /
    ((Wv a vx vy vz + vz) * mm η vx vy vz n.1 n.2 ^ 2)

/-- SPEC: MaterialX.PBRSpec.md L319-330. **Refracted directions**, per solid angle, on the
hemisphere `e t_z > 0` with `e = ±1`. -/
theorem refract_direction {Fr : ℝ → ℝ} (hF : ∀ t, Fr t ≤ 1) {e η a vx vy vz : ℝ}
    (he : e ^ 2 = 1) (hη : 0 < η) (hη1 : η ≠ 1) (ha : 0 < a) (hz : 0 < Wv a vx vy vz + vz)
    (hv : vx * vx + vy * vy + vz * vz = 1) (h : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in refractMap η vx vy vz '' Se e η vx vy vz,
        wCz q * (ENNReal.ofReal (refrDens Fr η a vx vy vz
          (invFunOn (refractMap η vx vy vz) (Se e η vx vy vz) q)) * h q) =
      ∫⁻ n in Se e η vx vy vz, ENNReal.ofReal (vndfXY a vx vy vz n) *
        (ENNReal.ofReal (1 - Fr (tdot vx vy vz n.1 n.2)) * h (refractMap η vx vy vz n)) := by
  have inj := injOn_Se (e := e) he hη hη1 hv
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℝ × ℝ))
    (measurableSet_Se e η vx vy vz) (f := refractMap η vx vy vz) (f' := refractDeriv η vx vy vz)
    (fun p hp => (hasFDerivAt_refractMap η vx vy vz hp.1 hp.2.2.1).hasFDerivWithinAt) inj]
  refine setLIntegral_congr_fun (measurableSet_Se e η vx vy vz) fun p hp => ?_
  rw [inj.leftInvOn_invFunOn hp]
  obtain ⟨x, y⟩ := p
  obtain ⟨hd, ht, hk, hez⟩ := hp
  simp only [] at hd ht hk hez ⊢
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hc : 0 < Real.sqrt (kk η vx vy vz x y) := Real.sqrt_pos.2 hk
  have htz : tZ η vx vy vz x y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hez; exact lt_irrefl _ hez
  have habs : 0 < |tZ η vx vy vz x y| := abs_pos.2 htz
  have hmm : mm η vx vy vz x y ≠ 0 := by
    obtain ⟨σ, hσ, hση⟩ := exists_sigma hη1
    intro h0
    have := sigma_mm_pos hη hσ hση ht hk
    rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have hdet : |(refractDeriv η vx vy vz (x, y)).det| =
      mm η vx vy vz x y ^ 2 * |tZ η vx vy vz x y| / (Nz x y * Real.sqrt (kk η vx vy vz x y)) := by
    have e := det_refractDeriv η vx vy vz (p := ((x, y) : ℝ × ℝ)) hd hk
    dsimp only at e
    rw [e]
    have hNc := mul_pos hN hc
    generalize mm η vx vy vz x y = M
    generalize tZ η vx vy vz x y = T
    generalize Real.sqrt (kk η vx vy vz x y) = c at hNc ⊢
    generalize Nz x y = N at hNc ⊢
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg M), abs_of_pos hNc]
  have hw : wCz (refractMap η vx vy vz (x, y)) = ENNReal.ofReal |tZ η vx vy vz x y|⁻¹ := by
    have u := refract_unit hv hd hk.le
    unfold wCz refractMap
    simp only []
    rw [show 1 - (tX η vx vy vz x y * tX η vx vy vz x y + tY η vx vy vz x y * tY η vx vy vz x y) =
      tZ η vx vy vz x y * tZ η vx vy vz x y by nlinarith [u], Real.sqrt_mul_self_eq_abs]
  have hF0 : 0 ≤ 1 - Fr (tdot vx vy vz x y) := by linarith [hF (tdot vx vy vz x y)]
  have hvn : 0 ≤ vndfXY a vx vy vz (x, y) := by
    rw [vndfXY_D ha hz (x, y) hd]
    have hD : 0 ≤ MtlxSpec.ggxD a a x y (Nz x y) := by unfold MtlxSpec.ggxD; positivity
    have : 0 ≤ vx * x + vy * y + vz * Nz x y := ht.le
    exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le hD) this) (mul_pos hz hN).le
  have hdetnn : 0 ≤ mm η vx vy vz x y ^ 2 * |tZ η vx vy vz x y| /
      (Nz x y * Real.sqrt (kk η vx vy vz x y)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) habs.le) (mul_pos hN hc).le
  rw [hdet, hw, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hdetnn,
    ← ENNReal.ofReal_mul (mul_nonneg hdetnn (inv_nonneg.2 habs.le)), ← ENNReal.ofReal_mul hvn]
  congr 2
  rw [vndfXY_D ha hz (x, y) hd]
  unfold refrDens
  simp only []
  have et : tdot vx vy vz x y = vx * x + vy * y + vz * Nz x y := rfl
  rw [et]
  have := hz.ne'
  have := hN.ne'
  have := habs.ne'
  have := hc.ne'
  field_simp

end MtlxSpec.LightBsdf.WalkDirection
