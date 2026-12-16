import MtlxSpec.Extension.LightBsdfHalfVndf

/-! EXT-SUPPORT: EXT-003 — the support of the sampled visible normals.

`stretch_image`: the unstretching map sends the open disk onto itself. `tdot_pos_iff`: for `q = Φ(p')`,
`n'·s > 0` exactly when `v·n > 0`, because `n'·s = L (v·n) / W`. -/

namespace MtlxSpec.LightBsdf.HalfSupport

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfStretch MtlxSpec.LightBsdf.HalfVndf
open MtlxSpec.LightBsdf.HalfDensity

/-- **The unstretching map is onto the open disk.** For `q` in the disk, `q = Φ(q / ℓ)` with
`ℓ² = a² (1 - |q|²) + |q|²`. -/
theorem stretch_surj {a : ℝ} (ha : 0 < a) {x y : ℝ} (hq : 0 < 1 - x * x - y * y) :
    ∃ p : ℝ × ℝ, 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ stretchMap a p = (x, y) := by
  have hm : 0 ≤ x * x + y * y := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have hℓ2 : 0 < a * a * (1 - (x * x + y * y)) + (x * x + y * y) := by
    nlinarith [mul_pos ha ha]
  set ℓ := Real.sqrt (a * a * (1 - (x * x + y * y)) + (x * x + y * y)) with hℓ
  have hℓp : 0 < ℓ := Real.sqrt_pos.2 hℓ2
  have hℓs : ℓ * ℓ = a * a * (1 - (x * x + y * y)) + (x * x + y * y) := Real.mul_self_sqrt hℓ2.le
  have hd : 0 < 1 - (x / ℓ) * (x / ℓ) - (y / ℓ) * (y / ℓ) := by
    have : 1 - (x / ℓ) * (x / ℓ) - (y / ℓ) * (y / ℓ) = a * a * (1 - (x * x + y * y)) / (ℓ * ℓ) := by
      field_simp; nlinarith [hℓs]
    rw [this]; apply div_pos; nlinarith [mul_pos ha ha]; positivity
  refine ⟨(x / ℓ, y / ℓ), hd, ?_⟩
  have hLs := Lq_sq ha hd
  have hLp := Lq_pos ha hd
  have hLe : Lq a (x / ℓ) (y / ℓ) = a / ℓ := by
    have h2 : Lq a (x / ℓ) (y / ℓ) * Lq a (x / ℓ) (y / ℓ) = (a / ℓ) * (a / ℓ) := by
      rw [hLs]; field_simp; nlinarith [hℓs]
    have := (mul_self_eq_mul_self_iff.1 h2)
    rcases this with h | h
    · exact h
    · exfalso; have : 0 < a / ℓ := div_pos ha hℓp; linarith
  simp only [stretchMap, stretchX, stretchY, hLe]
  ext <;> simp <;> field_simp

/-- `n'·s = L (v·n) / W` for `n = Φ(n')`. -/
theorem tdot_stretch {a vx vy vz x y : ℝ} (ha : 0 < a) (hz : 0 < vz) (hd : 0 < 1 - x * x - y * y) :
    tdot (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) x y =
      Lq a x y * (vx * (stretchMap a (x, y)).1 + vy * (stretchMap a (x, y)).2 +
        vz * Nz (stretchMap a (x, y)).1 (stretchMap a (x, y)).2) / Wv a vx vy vz := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hL := Lq_pos ha hd
  rw [Nz_stretch ha hd]
  unfold tdot
  simp only [stretchMap, stretchX, stretchY]
  field_simp

theorem tdot_pos_iff {a vx vy vz x y : ℝ} (ha : 0 < a) (hz : 0 < vz) (hd : 0 < 1 - x * x - y * y) :
    0 < tdot (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) x y ↔
      0 < vx * (stretchMap a (x, y)).1 + vy * (stretchMap a (x, y)).2 +
        vz * Nz (stretchMap a (x, y)).1 (stretchMap a (x, y)).2 := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hL := Lq_pos ha hd
  rw [tdot_stretch ha hz hd]
  constructor
  · intro h
    by_contra hneg
    rw [not_lt] at hneg
    have : Lq a x y * (vx * (stretchMap a (x, y)).1 + vy * (stretchMap a (x, y)).2 +
        vz * Nz (stretchMap a (x, y)).1 (stretchMap a (x, y)).2) / Wv a vx vy vz ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hL.le hneg) hW.le
    linarith
  · intro h
    positivity

theorem one_sub_stretch {a x y : ℝ} (ha : 0 < a) (hd : 0 < 1 - x * x - y * y) :
    1 - (stretchMap a (x, y)).1 * (stretchMap a (x, y)).1 -
      (stretchMap a (x, y)).2 * (stretchMap a (x, y)).2 = (Nz x y / Lq a x y) ^ 2 := by
  have hL := Lq_pos ha hd
  have hLs := Lq_sq ha hd
  have hNs : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  simp only [stretchMap, stretchX, stretchY]
  field_simp
  nlinarith [hLs, hNs]

/-- `Φ` maps the open disk into itself. -/
theorem stretch_mem {a x y : ℝ} (ha : 0 < a) (hd : 0 < 1 - x * x - y * y) :
    0 < 1 - (stretchMap a (x, y)).1 * (stretchMap a (x, y)).1 -
      (stretchMap a (x, y)).2 * (stretchMap a (x, y)).2 := by
  rw [one_sub_stretch ha hd]
  have := Real.sqrt_pos.2 hd
  have hL := Lq_pos ha hd
  exact pow_pos (div_pos this hL) 2

/-- The normals `n'` of the stretched view that face the stretched view: `n'·s > 0`. -/
def Tpos (a vx vy vz : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧
    0 < tdot (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) p.1 p.2}

/-- The normals that face the view: `v·n > 0` (the support of the visible-normal density). -/
def Sv (vx vy vz : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < 1 - q.1 * q.1 - q.2 * q.2 ∧ 0 < vx * q.1 + vy * q.2 + vz * Nz q.1 q.2}

/-- **`Φ` maps `{n'·s > 0}` onto `{v·n > 0}`.** -/
theorem image_Tpos {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) :
    stretchMap a '' Tpos a vx vy vz = Sv vx vy vz := by
  ext q
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hd, ht⟩, rfl⟩
    exact ⟨stretch_mem ha hd, (tdot_pos_iff ha hz hd).1 ht⟩
  · rintro ⟨hq, hv⟩
    obtain ⟨x, y⟩ := q
    obtain ⟨p, hp, hpq⟩ := stretch_surj ha hq
    obtain ⟨x', y'⟩ := p
    refine ⟨(x', y'), ⟨hp, ?_⟩, hpq⟩
    rw [tdot_pos_iff ha hz hp, hpq]
    exact hv

/-- The polynomial whose zero set contains `{c_z = 0}`: `4 (1 - r²)(A x + B y)² - C² (2 r² - 1)²`. -/
def Pz (A B C x y : ℝ) : ℝ :=
  4 * (1 - x * x - y * y) * (A * x + B * y) ^ 2 - C ^ 2 * (2 * (x * x + y * y) - 1) ^ 2

theorem cZ_zero_imp {A B C x y : ℝ} (hd : 0 < 1 - x * x - y * y) (h : cZ A B C x y = 0) :
    Pz A B C x y = 0 := by
  have hNs : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  unfold cZ tdot at h
  unfold Pz
  generalize Nz x y = N at hNs h
  have h1 : 2 * N * (A * x + B * y) = C * (1 - 2 * (N * N)) := by nlinarith [h]
  have h2 : 4 * (1 - x * x - y * y) * (A * x + B * y) ^ 2 = (2 * N * (A * x + B * y)) ^ 2 := by
    rw [← hNs]; ring
  have h3 : C ^ 2 * (2 * (x * x + y * y) - 1) ^ 2 = (C * (1 - 2 * (N * N))) ^ 2 := by
    rw [hNs]; ring
  rw [h2, h3, h1]; ring

/-- For fixed `x`, the zero set of `Pz` in `y` is finite when `C ≠ 0`. -/
theorem Pz_fiber_finite (A B : ℝ) {C : ℝ} (hC : C ≠ 0) (x : ℝ) : {y : ℝ | Pz A B C x y = 0}.Finite := by
  let p : Polynomial ℝ := 4 * (Polynomial.C (1 - x * x) - Polynomial.X ^ 2) *
      (Polynomial.C (A * x) + Polynomial.C B * Polynomial.X) ^ 2 -
    Polynomial.C (C ^ 2) * (2 * (Polynomial.C (x * x) + Polynomial.X ^ 2) - 1) ^ 2
  have hev : ∀ y : ℝ, p.eval y = Pz A B C x y := by
    intro y; simp [p, Pz]; ring
  have hne : p ≠ 0 := by
    intro h0
    have e : ∀ y : ℝ, Pz A B C x y = 0 := fun y => by rw [← hev, h0]; simp
    have h4 : Pz A B C x 0 - 4 * Pz A B C x 1 + 6 * Pz A B C x 2 - 4 * Pz A B C x 3 + Pz A B C x 4 =
        -96 * (B ^ 2 + C ^ 2) := by unfold Pz; ring
    rw [e 0, e 1, e 2, e 3, e 4] at h4
    have : 0 < B ^ 2 + C ^ 2 := by positivity
    linarith
  refine (Polynomial.finite_setOf_isRoot hne).subset fun y hy => ?_
  simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hev] at hy ⊢
  exact hy

/-- **The set `{c_z = 0}` has Lebesgue measure zero** (Fubini: each vertical fibre is finite). -/
theorem Zc_null (A B : ℝ) {C : ℝ} (hC : 0 < C) :
    volume {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ cZ A B C p.1 p.2 = 0} = 0 := by
  have hS : MeasurableSet {p : ℝ × ℝ | Pz A B C p.1 p.2 = 0} :=
    measurableSet_eq_fun (by unfold Pz; fun_prop) measurable_const
  have hnull : volume {p : ℝ × ℝ | Pz A B C p.1 p.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
    exact Filter.Eventually.of_forall fun x => (Pz_fiber_finite A B hC.ne' x).measure_zero _
  exact measure_mono_null (fun p hp => cZ_zero_imp hp.1 hp.2) hnull

open MtlxSpec.LightBsdf.HalfChange MtlxSpec.LightBsdf.HalfPush

/-- **The images of `Sp` and `Sm` tile the support `{v·n > 0}` up to a null set.** For every integrand `F`,
`∫_{Φ(Sp)} F + ∫_{Φ(Sm)} F = ∫_{Sv} F`. -/
theorem support_integral {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (F : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ q in stretchMap a '' Sp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz), F q) +
      ∫⁻ q in stretchMap a '' Sm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz), F q =
      ∫⁻ q in Sv vx vy vz, F q := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hc : 0 < vz / Wv a vx vy vz := div_pos hz hW
  set As := a * vx / Wv a vx vy vz
  set Bs := a * vy / Wv a vx vy vz
  set Cs := vz / Wv a vx vy vz
  set Zc : Set (ℝ × ℝ) := {p | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ cZ As Bs Cs p.1 p.2 = 0 ∧
    0 < tdot As Bs Cs p.1 p.2} with hZc
  have hT : Tpos a vx vy vz = (Sp As Bs Cs ∪ Sm As Bs Cs) ∪ Zc := by
    ext p
    simp only [Tpos, Sp, Sm, hZc, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, ht⟩
      rcases lt_trichotomy (cZ As Bs Cs p.1 p.2) 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hd, ht, h⟩)
      · exact Or.inr ⟨hd, h, ht⟩
      · exact Or.inl (Or.inl ⟨hd, ht, h⟩)
    · rintro ((⟨hd, ht, _⟩ | ⟨hd, ht, _⟩) | ⟨hd, _, ht⟩) <;> exact ⟨hd, ht⟩
  have hDk : ∀ S : Set (ℝ × ℝ), S ⊆ Dk → Set.InjOn (stretchMap a) S := fun S h => (stretch_injOn ha).mono h
  have hSp : Sp As Bs Cs ⊆ Dk := fun p hp => hp.1
  have hSm : Sm As Bs Cs ⊆ Dk := fun p hp => hp.1
  have hcont : ∀ S : Set (ℝ × ℝ), S ⊆ Dk → ContinuousOn (stretchMap a) S := fun S h p hp =>
    (stretchMap_differentiableAt ha (h hp)).continuousAt.continuousWithinAt
  have hmSm : MeasurableSet (stretchMap a '' Sm As Bs Cs) :=
    MeasurableSet.image_of_continuousOn_injOn (measurableSet_Sm _ _ _) (hcont _ hSm) (hDk _ hSm)
  have hdisj : Disjoint (stretchMap a '' Sp As Bs Cs) (stretchMap a '' Sm As Bs Cs) := by
    rw [Set.disjoint_left]
    rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
    have := (stretch_injOn ha) (hSm hp') (hSp hp) hpp
    subst this
    exact absurd hp.2.2 (not_lt.2 hp'.2.2.le)
  have hZnull : volume (stretchMap a '' Zc) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ ?_
    · intro p hp
      exact (stretchMap_differentiableAt ha hp.1).differentiableWithinAt
    · refine measure_mono_null (t := {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ cZ As Bs Cs p.1 p.2 = 0})
        (fun p hp => ⟨hp.1, hp.2.1⟩) (Zc_null As Bs hc)
  have hSv : Sv vx vy vz = ((stretchMap a '' Sp As Bs Cs) ∪ (stretchMap a '' Sm As Bs Cs)) ∪
      stretchMap a '' Zc := by
    rw [← image_Tpos (vx := vx) (vy := vy) ha hz, hT, Set.image_union, Set.image_union]
  rw [hSv, setLIntegral_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 hZnull)),
    lintegral_union hmSm hdisj]

/-- **The law of the sampled normal on its support.** For `a > 0`, `v_z > 0` and measurable `f`,
`E[f(Φ(n'))] = ∫_{v·n > 0} vndfXY · f`: the visible-normal density of `v`, on the whole set of normals that
face the view. Together with `vndfXY_eq` this is `G₁ D (v·n) / (v_z N)` for a unit `v`. -/
theorem vndf_law_support {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Gpm (fun q => f (stretchMap a (hvp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (fun q => f (stretchMap a (hvm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1) =
      ∫⁻ q in Sv vx vy vz, ENNReal.ofReal (vndfXY a vx vy vz q) * f q := by
  rw [vndf_law ha hz f hf]
  exact support_integral ha hz (fun q => ENNReal.ofReal (vndfXY a vx vy vz q) * f q)

end MtlxSpec.LightBsdf.HalfSupport
