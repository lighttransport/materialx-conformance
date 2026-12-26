import MtlxSpec.Extension.LightBsdfWalkDirection
import MtlxSpec.Extension.LightBsdfWalkLaw
import MtlxSpec.Extension.LightBsdfWalkScatter
import MtlxSpec.Extension.LightBsdfTransmit
import MtlxSpec.Extension.LightBsdfWalkPath

/-! EXT-SUPPORT: EXT-003 — the rough dielectric walk samples a reciprocal BSDF.

A direction is `(s, h, p)`: the side `s` it travels on, the hemisphere `h` (`true` = up in that
side's own frame) and its disk coordinates `p`; `μ` is solid angle. `K` is the kernel, written in
the direction vectors: `F D / (4 n²)` for a reflection and `(1 - F) D (v·m)(-m·T) / |n' T - n w|²`
for a refraction. `K_neg`: it is unchanged when the path is read backwards. `step_law`: one
collision of `lb_walk` (visible normal, then the Fresnel coin) is the integral against
`q = K n'² / (z rate)`.

`walk` is the whole process. `walk_samples_bsdf`: it leaves after `m + 1` collisions with density
`cos · f_m`; `walk_reciprocal`: `f = Σ f_m` is reciprocal.

The normal is drawn with its law `vndfXY` on the normals facing the view; `vndf_support_any` shows
that `lb_half` has that law. Assumed: isotropic roughness, exact arithmetic, different indices on
the two sides, no bounce cap, none of the near-vertical and near-horizontal shortcuts, and a
starting direction that is not exactly vertical or horizontal (a null set). -/

namespace MtlxSpec.LightBsdf.WalkDielectric

open MeasureTheory Set Real Function
open scoped ENNReal Classical
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfChange
open MtlxSpec.LightBsdf.HalfDensity MtlxSpec.LightBsdf.HalfPush
open MtlxSpec.LightBsdf.HalfVndf MtlxSpec.LightBsdf.HalfSupport
open MtlxSpec.LightBsdf.HalfCap
open MtlxSpec.LightBsdf.RefractJacobian MtlxSpec.LightBsdf.RefractPush
open MtlxSpec.LightBsdf.WalkDirection MtlxSpec.LightBsdf.WalkReverse MtlxSpec.LightBsdf.WalkPath
open MtlxSpec.LightBsdf.WalkLaw MtlxSpec.LightBsdf.WalkSumRefract MtlxSpec.LightBsdf.Walk

/-- A direction: side, hemisphere in that side's frame, disk coordinates. -/
abbrev D3 := Bool × Bool × (ℝ × ℝ)

/-- Away from the horizon and the pole. -/
def Good (p : ℝ × ℝ) : Prop := 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < p.1 * p.1 + p.2 * p.2

theorem measurableSet_Good : MeasurableSet {p : ℝ × ℝ | Good p} :=
  (measurableSet_lt measurable_const
      (by fun_prop : Measurable fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2)).inter
    (measurableSet_lt measurable_const
      (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 * p.1 + p.2 * p.2))

/-- The vertical component. -/
noncomputable def wz (w : D3) : ℝ := if w.2.1 then Nz w.2.2.1 w.2.2.2 else -Nz w.2.2.1 w.2.2.2

/-- Reversal of a direction. -/
def neg (w : D3) : D3 := (w.1, !w.2.1, (-w.2.2.1, -w.2.2.2))

theorem neg_neg' (w : D3) : neg (neg w) = w := by
  obtain ⟨s, h, x, y⟩ := w
  simp [neg]

theorem Nz_neg (x y : ℝ) : Nz (-x) (-y) = Nz x y := by unfold Nz; rw [neg_mul_neg, neg_mul_neg]

theorem wz_neg (w : D3) : wz (neg w) = -wz w := by
  obtain ⟨s, h, x, y⟩ := w
  cases h <;> simp [wz, neg, Nz_neg]

theorem good_neg (p : ℝ × ℝ) : Good (-p.1, -p.2) ↔ Good p := by
  unfold Good; simp only [neg_mul_neg]

theorem measurable_Nz' {β : Type*} [MeasurableSpace β] {f g : β → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun b => Nz (f b) (g b) := by
  unfold Nz; fun_prop

theorem measurable_wz : Measurable wz := by
  unfold wz
  have h : MeasurableSet {w : D3 | w.2.1 = true} :=
    measurable_snd.fst (measurableSet_singleton true)
  exact Measurable.ite h (measurable_Nz' measurable_snd.snd.fst measurable_snd.snd.snd)
    (measurable_Nz' measurable_snd.snd.fst measurable_snd.snd.snd).neg

theorem measurable_neg : Measurable neg := by
  unfold neg
  exact measurable_fst.prodMk (((measurable_of_countable Bool.not).comp measurable_snd.fst).prodMk
    (measurable_snd.snd.fst.neg.prodMk measurable_snd.snd.snd.neg))

noncomputable def negE : D3 ≃ᵐ D3 where
  toFun := neg
  invFun := neg
  left_inv := neg_neg'
  right_inv := neg_neg'
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

/-- Solid angle on one hemisphere, in disk coordinates. -/
noncomputable def dm : Measure (ℝ × ℝ) :=
  (volume.restrict {p | 0 < 1 - p.1 * p.1 - p.2 * p.2}).withDensity wCz

/-- Solid angle on both hemispheres of both sides. -/
noncomputable def μ : Measure D3 :=
  (Measure.count : Measure Bool).prod ((Measure.count : Measure Bool).prod dm)

instance : SigmaFinite dm := by
  unfold dm wCz
  exact SigmaFinite.withDensity_ofReal _

instance : SigmaFinite μ := by unfold μ; infer_instance

theorem dm_preserving : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, -p.2)) dm dm := by
  have hm : Measurable (fun p : ℝ × ℝ => (-p.1, -p.2)) :=
    measurable_fst.neg.prodMk measurable_snd.neg
  have hv : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, -p.2)) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hw : ∀ p : ℝ × ℝ, wCz (-p.1, -p.2) = wCz p := fun p => by
    unfold wCz; simp only [neg_mul_neg]
  refine ⟨hm, ?_⟩
  refine Measure.ext fun t ht => ?_
  rw [Measure.map_apply hm ht]
  unfold dm
  rw [withDensity_apply _ (hm ht), withDensity_apply _ ht, Measure.restrict_restrict (hm ht),
    Measure.restrict_restrict ht]
  have e : (fun p : ℝ × ℝ => (-p.1, -p.2)) ⁻¹' t ∩ {p | 0 < 1 - p.1 * p.1 - p.2 * p.2} =
      (fun p : ℝ × ℝ => (-p.1, -p.2)) ⁻¹' (t ∩ {p | 0 < 1 - p.1 * p.1 - p.2 * p.2}) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, neg_mul_neg]
  rw [e]
  conv_rhs => rw [← hv.map_eq]
  rw [setLIntegral_map (ht.inter hS) measurable_wCz hm]
  exact lintegral_congr fun p => (hw p).symm

theorem neg_preserving : MeasurePreserving negE μ μ := by
  have hc : MeasurePreserving Bool.not (Measure.count : Measure Bool) Measure.count := by
    refine ⟨measurable_of_countable _, ?_⟩
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
    have e : Bool.not ⁻¹' {b} = {!b} := by ext c; cases b <;> cases c <;> simp
    rw [e, Measure.count_singleton, Measure.count_singleton]
  exact (MeasurePreserving.id (Measure.count : Measure Bool)).prod (hc.prod dm_preserving)

/-- Roughness, the refractive index of each side, and the reflectance `R s c` at the interface for a
ray arriving on side `s` with incidence cosine `c`. The walk needs no more of `R` than these: it is a
probability, the same from both sides along the refracted ray, and total under total internal
reflection. `Surf.fresnel` is `lb_walk`'s bare interface; `LightBsdfWalkFilm` has the thin film. -/
structure Surf where
  a : ℝ
  n : Bool → ℝ
  R : Bool → ℝ → ℝ
  ha : 0 < a
  hn : ∀ s, 0 < n s
  hne : n true ≠ n false
  R_nonneg : ∀ s c, 0 ≤ R s c
  R_le : ∀ s c, R s c ≤ 1
  R_meas : ∀ s, Measurable (R s)
  R_tir : ∀ s c, 1 - (n s / n (!s)) ^ 2 * (1 - c ^ 2) ≤ 0 → R s c = 1
  R_recip : ∀ s c, 0 < c → 0 < 1 - (n s / n (!s)) ^ 2 * (1 - c ^ 2) →
    R (!s) (Real.sqrt (1 - (n s / n (!s)) ^ 2 * (1 - c ^ 2))) = R s c

/-- The bare dielectric interface. -/
noncomputable def Surf.fresnel (a : ℝ) (n : Bool → ℝ) (ha : 0 < a) (hn : ∀ s, 0 < n s)
    (hne : n true ≠ n false) : Surf where
  a := a
  n := n
  R s c := min (lbFresnel (n s / n (!s)) c) 1
  ha := ha
  hn := hn
  hne := hne
  R_nonneg s c := by
    refine le_min ?_ zero_le_one
    unfold lbFresnel
    split_ifs <;> positivity
  R_le _ _ := min_le_right _ _
  R_meas s := by
    unfold lbFresnel
    refine Measurable.min (Measurable.ite ?_ measurable_const ?_) measurable_const
    · exact measurableSet_le (by fun_prop) measurable_const
    · fun_prop
  R_tir s c h := by simp only [lbFresnel, if_pos h, min_self]
  R_recip s c hc hk := by
    have e : n (!s) / n (!!s) = 1 / (n s / n (!s)) := by rw [Bool.not_not, one_div_div]
    rw [e, MtlxSpec.LightBsdf.Transmit.lbFresnel_reciprocal (div_pos (hn _) (hn _)) hc hk]

variable (S : Surf)

/-- `η` for a ray arriving on side `s`. -/
noncomputable def eta (s : Bool) : ℝ := S.n s / S.n (!s)

theorem eta_pos (s : Bool) : 0 < eta S s := div_pos (S.hn _) (S.hn _)

theorem eta_ne (s : Bool) : eta S s ≠ 1 := by
  unfold eta
  intro h
  rw [div_eq_one_iff_eq (S.hn _).ne'] at h
  cases s
  · exact S.hne h.symm
  · exact S.hne h

theorem eta_not (s : Bool) : eta S (!s) = 1 / eta S s := by
  unfold eta; rw [Bool.not_not, one_div_div]

/-- The reflectance the coin uses. -/
noncomputable def Fr (s : Bool) (c : ℝ) : ℝ := S.R s c

theorem Fr_le (s : Bool) (c : ℝ) : Fr S s c ≤ 1 := S.R_le s c

theorem Fr_nonneg (s : Bool) (c : ℝ) : 0 ≤ Fr S s c := S.R_nonneg s c

theorem measurable_Fr {β : Type*} [MeasurableSpace β] (s : Bool) {f : β → ℝ} (hf : Measurable f) :
    Measurable fun b => Fr S s (f b) := (S.R_meas s).comp hf

/-- SPEC: MaterialX.PBRSpec.md L319-330. Kernel of a reflection on side `s`, from the two
directions. -/
noncomputable def Kr (s : Bool) (x y z x' y' z' : ℝ) : ℝ :=
  let d1 := x' - x
  let d2 := y' - y
  let d3 := z' - z
  let L := Real.sqrt (d1 * d1 + d2 * d2 + d3 * d3)
  if 0 < d3 then Fr S s (L / 2) * MtlxSpec.ggxD S.a S.a (d1 / L) (d2 / L) (d3 / L) / (4 * S.n s ^ 2)
  else 0

/-- SPEC: MaterialX.PBRSpec.md L319-330. The half vector `±g / |g|` with positive `z`, its cosines
with the two directions, and the kernel. -/
noncomputable def Kg (s : Bool) (x y z x' y' z' g1 g2 g3 : ℝ) : ℝ :=
  let L := Real.sqrt (g1 * g1 + g2 * g2 + g3 * g3)
  let e : ℝ := if 0 < g3 then 1 else -1
  let m1 := e * g1 / L
  let m2 := e * g2 / L
  let m3 := e * g3 / L
  let c := -(x * m1 + y * m2 + z * m3)
  let ct := -(m1 * x' + m2 * y' + m3 * (-z'))
  if g3 ≠ 0 ∧ 0 < c ∧ 0 < ct then
    (1 - Fr S s c) * MtlxSpec.ggxD S.a S.a m1 m2 m3 * c * ct / L ^ 2
  else 0

/-- SPEC: MaterialX.PBRSpec.md L319-330. Kernel of a refraction from side `s`; `(x', y', z')` is in
the other side's frame, so the transmitted vector is `(x', y', -z')` and `g = n' T - n w`. -/
noncomputable def Kt (s : Bool) (x y z x' y' z' : ℝ) : ℝ :=
  Kg S s x y z x' y' z' (S.n (!s) * x' - S.n s * x) (S.n (!s) * y' - S.n s * y)
    (-(S.n (!s) * z') - S.n s * z)

/-- SPEC: MaterialX.PBRSpec.md L319-330. The kernel. -/
noncomputable def K (w w' : D3) : ℝ :=
  if Good w.2.2 ∧ Good w'.2.2 then
    (if w'.1 = w.1 then Kr S w.1 w.2.2.1 w.2.2.2 (wz w) w'.2.2.1 w'.2.2.2 (wz w')
     else Kt S w.1 w.2.2.1 w.2.2.2 (wz w) w'.2.2.1 w'.2.2.2 (wz w'))
  else 0

theorem ggx_nonneg (x y z : ℝ) : 0 ≤ MtlxSpec.ggxD S.a S.a x y z :=
  MtlxSpec.ggxD_nonneg _ _ _ _ _ S.ha S.ha

theorem K_nonneg (w w' : D3) : 0 ≤ K S w w' := by
  unfold K
  split_ifs
  · unfold Kr
    simp only []
    split_ifs
    · exact div_nonneg (mul_nonneg (Fr_nonneg _ _ _) (ggx_nonneg _ _ _ _)) (by positivity)
    · exact le_rfl
  · unfold Kt Kg
    simp only []
    split_ifs
    all_goals first
      | exact le_rfl
      | (have h := ‹_ ∧ _ ∧ _›
         refine div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 (Fr_le S _ _))
           (ggx_nonneg S _ _ _)) h.2.1.le) h.2.2.le) (sq_nonneg _))
  · exact le_rfl

theorem unit_w {w : D3} (h : Good w.2.2) :
    w.2.2.1 * w.2.2.1 + w.2.2.2 * w.2.2.2 + wz w * wz w = 1 := by
  have hN : Nz w.2.2.1 w.2.2.2 * Nz w.2.2.1 w.2.2.2 = 1 - w.2.2.1 * w.2.2.1 - w.2.2.2 * w.2.2.2 :=
    Real.mul_self_sqrt h.1.le
  have : wz w * wz w = Nz w.2.2.1 w.2.2.2 * Nz w.2.2.1 w.2.2.2 := by
    unfold wz; split_ifs <;> ring
  linarith

/-- The transmission kernel read backwards, for unit vectors. -/
private theorem Kt_neg (s : Bool) {x y z x' y' z' : ℝ} (hw : x * x + y * y + z * z = 1)
    (hw' : x' * x' + y' * y' + z' * z' = 1) :
    Kt S (!s) (-x') (-y') (-z') (-x) (-y) (-z) = Kt S s x y z x' y' z' := by
  unfold Kt
  have hn := S.hn s
  have hn' := S.hn (!s)
  have e1 : S.n (!(!s)) * -x - S.n (!s) * -x' = S.n (!s) * x' - S.n s * x := by
    rw [Bool.not_not]; ring
  have e2 : S.n (!(!s)) * -y - S.n (!s) * -y' = S.n (!s) * y' - S.n s * y := by
    rw [Bool.not_not]; ring
  have e3 : -(S.n (!(!s)) * -z) - S.n (!s) * -z' = -(-(S.n (!s) * z') - S.n s * z) := by
    rw [Bool.not_not]; ring
  rw [e1, e2, e3]
  set g1 := S.n (!s) * x' - S.n s * x with hg1
  set g2 := S.n (!s) * y' - S.n s * y with hg2
  set g3 := -(S.n (!s) * z') - S.n s * z with hg3
  by_cases h3 : g3 = 0
  · unfold Kg
    simp [h3]
  have hL2 : 0 < g1 * g1 + g2 * g2 + g3 * g3 := by
    have := mul_self_pos.2 h3
    nlinarith [mul_self_nonneg g1, mul_self_nonneg g2]
  have hL := Real.sqrt_pos.2 hL2
  have hLs := Real.mul_self_sqrt hL2.le
  have hsq : -g3 * -g3 = g3 * g3 := by ring
  unfold Kg
  simp only [hsq]
  set L := Real.sqrt (g1 * g1 + g2 * g2 + g3 * g3) with hLdef
  set e : ℝ := if 0 < g3 then 1 else -1 with he
  have he' : (if 0 < -g3 then (1 : ℝ) else -1) = -e := by
    rcases lt_or_gt_of_ne h3 with h | h
    · rw [he, if_pos (neg_pos.2 h), if_neg (not_lt.2 h.le), neg_neg]
    · rw [he, if_neg (not_lt.2 (neg_nonpos.2 h.le)), if_pos h]
  have he2 : e * e = 1 := by rw [he]; split_ifs <;> ring
  rw [he']
  set m1 := e * g1 / L with hm1
  set m2 := e * g2 / L with hm2
  set m3 := e * g3 / L with hm3
  have a1 : -e * g1 / L = -m1 := by rw [hm1]; ring
  have a2 : -e * g2 / L = -m2 := by rw [hm2]; ring
  have a3 : -e * -g3 / L = m3 := by rw [hm3]; ring
  rw [a1, a2, a3]
  set c := -(x * m1 + y * m2 + z * m3) with hc
  set ct := -(m1 * x' + m2 * y' + m3 * (-z')) with hct
  have c1 : -(-x' * -m1 + -y' * -m2 + -z' * m3) = ct := by rw [hct]; ring
  have c2 : -(-m1 * -x + -m2 * -y + m3 * - -z) = c := by rw [hc]; ring
  rw [c1, c2]
  have hg : g3 ≠ 0 ∧ 0 < c ∧ 0 < ct → -g3 ≠ 0 ∧ 0 < ct ∧ 0 < c :=
    fun h => ⟨neg_ne_zero.2 h.1, h.2.2, h.2.1⟩
  by_cases hcond : 0 < c ∧ 0 < ct
  swap
  · rw [if_neg (fun h => hcond ⟨h.2.2, h.2.1⟩), if_neg (fun h => hcond h.2)]
  obtain ⟨hc0, hct0⟩ := hcond
  rw [if_pos ⟨neg_ne_zero.2 h3, hct0, hc0⟩, if_pos ⟨h3, hc0, hct0⟩]
  -- Snell: `T = λ m + η w`
  set η := eta S s with hη
  set lam := e * L / S.n (!s) with hlam
  have hLne := hL.ne'
  have hn'ne := hn'.ne'
  have hm : m1 * m1 + m2 * m2 + m3 * m3 = 1 := by
    have : m1 * m1 + m2 * m2 + m3 * m3 = e * e * (g1 * g1 + g2 * g2 + g3 * g3) / (L * L) := by
      rw [hm1, hm2, hm3]; field_simp
    rw [this, he2, ← hLs, one_mul, div_self (mul_ne_zero hLne hLne)]
  have key : ∀ g t v m : ℝ, g = S.n (!s) * t - S.n s * v → m = e * g / L → t = lam * m + η * v := by
    intro g t v m hg hm
    have : lam * m = g / S.n (!s) := by
      rw [hlam, hm]; field_simp
      linear_combination g * he2
    rw [this, hg, hη]
    unfold eta
    field_simp
    ring
  have t1 := key g1 x' x m1 hg1 hm1
  have t2 := key g2 y' y m2 hg2 hm2
  have t3 := key g3 (-z') z m3 (by rw [hg3]; ring) hm3
  have hct' : ct = -lam + η * c := by
    rw [hct, t1, t2, t3, hc]; linear_combination (-lam) * hm
  have hk : 1 - η ^ 2 * (1 - c ^ 2) = ct ^ 2 := by
    have h1 : (lam * m1 + η * x) * (lam * m1 + η * x) + (lam * m2 + η * y) * (lam * m2 + η * y) +
        (lam * m3 + η * z) * (lam * m3 + η * z) = 1 := by
      rw [← t1, ← t2, ← t3, neg_mul_neg]; exact hw'
    have hmw : m1 * x + m2 * y + m3 * z = -c := by rw [hc]; ring
    have h2 : lam ^ 2 - 2 * η * lam * c + η ^ 2 = 1 := by
      linear_combination h1 - lam ^ 2 * hm - η ^ 2 * hw - 2 * lam * η * hmw
    rw [hct']; linear_combination -h2
  have hF : Fr S (!s) ct = Fr S s c := by
    have hkpos : 0 < 1 - η ^ 2 * (1 - c ^ 2) := by rw [hk]; exact pow_pos hct0 2
    have := S.R_recip s c hc0 (by rw [show S.n s / S.n (!s) = η from hη.symm]; exact hkpos)
    rw [show S.n s / S.n (!s) = η from hη.symm, hk, Real.sqrt_sq hct0.le] at this
    exact this
  have hD : MtlxSpec.ggxD S.a S.a (-m1) (-m2) m3 = MtlxSpec.ggxD S.a S.a m1 m2 m3 := by
    unfold MtlxSpec.ggxD; rw [neg_div, neg_div, neg_sq, neg_sq]
  rw [hF, hD]
  ring

/-- SPEC: MaterialX.PBRSpec.md L319-330. **The kernel is reciprocal.** -/
theorem K_neg (w w' : D3) : K S (neg w') (neg w) = K S w w' := by
  unfold K
  have g1 : Good (neg w').2.2 ↔ Good w'.2.2 := good_neg _
  have g2 : Good (neg w).2.2 ↔ Good w.2.2 := good_neg _
  by_cases h : Good w.2.2 ∧ Good w'.2.2
  swap
  · rw [if_neg h, if_neg (fun h' => h ⟨g2.1 h'.2, g1.1 h'.1⟩)]
  rw [if_pos h, if_pos ⟨g1.2 h.2, g2.2 h.1⟩]
  simp only [wz_neg]
  simp only [neg]
  by_cases hs : w'.1 = w.1
  · simp only [hs, ↓reduceIte]
    unfold Kr
    simp only [neg_sub_neg]
  · have hs' : w'.1 = !w.1 := by
      revert hs; cases w'.1 <;> cases w.1 <;> simp
    simp only [hs, Ne.symm hs, ↓reduceIte]
    rw [hs']
    exact Kt_neg S w.1 (unit_w h.1) (unit_w h.2)

/-- The stretched length of a direction. -/
noncomputable def len (w : D3) : ℝ := Wv S.a w.2.2.1 w.2.2.2 (wz w)

theorem len_neg (w : D3) : len S (neg w) = len S w := by
  unfold len
  rw [wz_neg]
  unfold Wv neg
  simp only [neg_mul_neg]

private theorem abs_wz {w : D3} (h : Good w.2.2) : |wz w| = Nz w.2.2.1 w.2.2.2 := by
  have hN : 0 < Nz w.2.2.1 w.2.2.2 := Real.sqrt_pos.2 h.1
  unfold wz; split_ifs
  · exact abs_of_pos hN
  · rw [abs_neg]; exact abs_of_pos hN

private theorem abs_lt_len {w : D3} (h : Good w.2.2) : |wz w| < len S w := by
  unfold len Wv
  rw [← Real.sqrt_mul_self_eq_abs]
  exact Real.sqrt_lt_sqrt (mul_self_nonneg _) (lt_add_of_pos_left _ (mul_pos (mul_pos S.ha S.ha) h.2))

/-- Smith's `Λ`, or `1` on the null set where it is not defined. -/
noncomputable def lam (w : D3) : ℝ :=
  if 0 < (len S w / |wz w| - 1) / 2 then (len S w / |wz w| - 1) / 2 else 1

noncomputable def dir (w : D3) : Dir := ⟨lam S w, w.2.1⟩

noncomputable def zed (w : D3) : ℝ := if 0 < Nz w.2.2.1 w.2.2.2 then Nz w.2.2.1 w.2.2.2 else 1

theorem lam_pos (w : D3) : 0 < lam S w := by
  unfold lam; split_ifs with h
  · exact h
  · exact one_pos

theorem zed_pos (w : D3) : 0 < zed w := by
  unfold zed; split_ifs with h
  · exact h
  · exact one_pos

theorem dir_neg (w : D3) : dir S (neg w) = (dir S w).rev := by
  have h : lam S (neg w) = lam S w := by
    unfold lam; rw [len_neg, wz_neg, abs_neg]
  unfold dir Dir.rev
  rw [h]; rfl

theorem zed_neg (w : D3) : zed (neg w) = zed w := by
  unfold zed neg; simp only [Nz_neg]

theorem rate_dir_pos (w : D3) : 0 < rate (dir S w) := by
  have := lam_pos S w
  unfold rate dir
  split_ifs <;> simp only [] <;> linarith

/-- The projected area `P = rate · z`. -/
theorem rate_zed {w : D3} (h : Good w.2.2) :
    rate (dir S w) * zed w = (len S w - wz w) / 2 := by
  have hN : 0 < Nz w.2.2.1 w.2.2.2 := Real.sqrt_pos.2 h.1
  have hz : wz w ≠ 0 := fun h0 => by
    have := abs_wz h; rw [h0, abs_zero] at this; linarith
  have hl : 0 < (len S w / |wz w| - 1) / 2 := by
    have h1 := abs_lt_len S h
    have h2 : 0 < |wz w| := abs_pos.2 hz
    have : 1 < len S w / |wz w| := (one_lt_div h2).2 h1
    linarith
  have hd : dir S w = ⟨(len S w / |wz w| - 1) / 2, decide (0 < wz w)⟩ := by
    have hh : w.2.1 = decide (0 < wz w) := by
      unfold wz
      cases hb : w.2.1
      · simp [hN.le]
      · simp [hN]
    unfold dir lam
    rw [if_pos hl, ← hh]
  have hzed : zed w = |wz w| := by unfold zed; rw [if_pos hN, abs_wz h]
  rw [hd, hzed]
  exact rate_mul_cos _ _ hz

/-- The density of the next direction per solid angle. -/
noncomputable def q (w w' : D3) : ℝ := K S w w' * S.n w'.1 ^ 2 / (zed w * rate (dir S w))

theorem q_eq (w w' : D3) : rate (dir S w) * q S w w' = K S w w' * S.n w'.1 ^ 2 / zed w := by
  have := (rate_dir_pos S w).ne'
  have := (zed_pos w).ne'
  unfold q
  field_simp

theorem measurable_lam : Measurable (lam S) := by
  have h : Measurable fun w : D3 => (len S w / |wz w| - 1) / 2 := by
    have hz := measurable_wz
    have ha : Measurable fun w : D3 => |wz w| := continuous_abs.measurable.comp hz
    unfold len Wv
    fun_prop
  unfold lam
  exact Measurable.ite (measurableSet_lt measurable_const h) h measurable_const

theorem measurable_zed : Measurable zed := by
  have h : Measurable fun w : D3 => Nz w.2.2.1 w.2.2.2 :=
    measurable_Nz' measurable_snd.snd.fst measurable_snd.snd.snd
  unfold zed
  exact Measurable.ite (measurableSet_lt measurable_const h) h measurable_const

theorem measurable_K : Measurable (uncurry (K S)) := by
  have a : Measurable fun r : D3 × D3 => r.1.2.2.1 := measurable_fst.snd.snd.fst
  have b : Measurable fun r : D3 × D3 => r.1.2.2.2 := measurable_fst.snd.snd.snd
  have c : Measurable fun r : D3 × D3 => wz r.1 := measurable_wz.comp measurable_fst
  have d : Measurable fun r : D3 × D3 => r.2.2.2.1 := measurable_snd.snd.snd.fst
  have e : Measurable fun r : D3 × D3 => r.2.2.2.2 := measurable_snd.snd.snd.snd
  have f : Measurable fun r : D3 × D3 => wz r.2 := measurable_wz.comp measurable_snd
  have hKr : ∀ s, Measurable fun r : D3 × D3 =>
      Kr S s r.1.2.2.1 r.1.2.2.2 (wz r.1) r.2.2.2.1 r.2.2.2.2 (wz r.2) := by
    intro s
    unfold Kr MtlxSpec.ggxD
    simp only []
    refine Measurable.ite (measurableSet_lt measurable_const (f.sub c)) ?_ measurable_const
    have hF := measurable_Fr S s (f := fun r : D3 × D3 =>
      Real.sqrt ((r.2.2.2.1 - r.1.2.2.1) * (r.2.2.2.1 - r.1.2.2.1) +
        (r.2.2.2.2 - r.1.2.2.2) * (r.2.2.2.2 - r.1.2.2.2) +
        (wz r.2 - wz r.1) * (wz r.2 - wz r.1)) / 2) (by fun_prop)
    fun_prop
  have hKt : ∀ s, Measurable fun r : D3 × D3 =>
      Kt S s r.1.2.2.1 r.1.2.2.2 (wz r.1) r.2.2.2.1 r.2.2.2.2 (wz r.2) := by
    intro s
    unfold Kt
    have g1 : Measurable fun r : D3 × D3 => S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1 := by fun_prop
    have g2 : Measurable fun r : D3 × D3 => S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2 := by fun_prop
    have g3 : Measurable fun r : D3 × D3 => -(S.n (!s) * wz r.2) - S.n s * wz r.1 := by fun_prop
    revert g1 g2 g3
    generalize (fun r : D3 × D3 => S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) = G1'
    intro _
    have g1 : Measurable fun r : D3 × D3 => S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1 := by fun_prop
    intro g2 g3
    have he : Measurable fun r : D3 × D3 =>
        (if 0 < -(S.n (!s) * wz r.2) - S.n s * wz r.1 then (1 : ℝ) else -1) :=
      Measurable.ite (measurableSet_lt measurable_const g3) measurable_const measurable_const
    unfold Kg MtlxSpec.ggxD
    simp only []
    refine Measurable.ite ?_ ?_ measurable_const
    · refine measurableSet_setOf.2 (Measurable.and (measurableSet_setOf.1
        (measurableSet_eq_fun g3 measurable_const).compl) (Measurable.and
          (measurableSet_setOf.1 (measurableSet_lt measurable_const ?_))
          (measurableSet_setOf.1 (measurableSet_lt measurable_const ?_))))
      · fun_prop
      · fun_prop
    · have hF := measurable_Fr S s (f := fun r : D3 × D3 =>
        -(r.1.2.2.1 * ((if 0 < -(S.n (!s) * wz r.2) - S.n s * wz r.1 then (1 : ℝ) else -1) *
            (S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) / Real.sqrt (
              (S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) * (S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) +
              (S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2) * (S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2) +
              (-(S.n (!s) * wz r.2) - S.n s * wz r.1) * (-(S.n (!s) * wz r.2) - S.n s * wz r.1))) +
          r.1.2.2.2 * ((if 0 < -(S.n (!s) * wz r.2) - S.n s * wz r.1 then (1 : ℝ) else -1) *
            (S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2) / Real.sqrt (
              (S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) * (S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) +
              (S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2) * (S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2) +
              (-(S.n (!s) * wz r.2) - S.n s * wz r.1) * (-(S.n (!s) * wz r.2) - S.n s * wz r.1))) +
          wz r.1 * ((if 0 < -(S.n (!s) * wz r.2) - S.n s * wz r.1 then (1 : ℝ) else -1) *
            (-(S.n (!s) * wz r.2) - S.n s * wz r.1) / Real.sqrt (
              (S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) * (S.n (!s) * r.2.2.2.1 - S.n s * r.1.2.2.1) +
              (S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2) * (S.n (!s) * r.2.2.2.2 - S.n s * r.1.2.2.2) +
              (-(S.n (!s) * wz r.2) - S.n s * wz r.1) * (-(S.n (!s) * wz r.2) - S.n s * wz r.1)))))
        (by fun_prop)
      fun_prop
  have hG : MeasurableSet {r : D3 × D3 | Good r.1.2.2 ∧ Good r.2.2.2} :=
    (measurable_fst.snd.snd measurableSet_Good).inter (measurable_snd.snd.snd measurableSet_Good)
  have hside : ∀ s : Bool, MeasurableSet {r : D3 × D3 | r.1.1 = s} := fun s =>
    measurable_fst.fst (measurableSet_singleton s)
  have hsame : MeasurableSet {r : D3 × D3 | r.2.1 = r.1.1} :=
    measurableSet_eq_fun measurable_snd.fst measurable_fst.fst
  have split : ∀ F : Bool → D3 × D3 → ℝ, (∀ s, Measurable (F s)) →
      Measurable fun r => F r.1.1 r := by
    intro F hF
    have e : (fun r : D3 × D3 => F r.1.1 r) = fun r => if r.1.1 = true then F true r else F false r := by
      funext r; cases h : r.1.1 <;> simp
    rw [e]; exact Measurable.ite (hside true) (hF _) (hF _)
  unfold uncurry K
  exact Measurable.ite hG (Measurable.ite hsame (split _ hKr) (split _ hKt)) measurable_const

/-- The walk's data. -/
noncomputable def data : Data D3 where
  dir := dir S
  side := Prod.fst
  q := q S
  lam_pos := lam_pos S
  lam_meas := measurable_lam S
  up_meas := measurable_snd.fst
  side_meas := measurable_fst
  q_meas := by
    have h1 : Measurable fun r : D3 × D3 => S.n r.2.1 :=
      (measurable_of_countable S.n).comp measurable_snd.fst
    have h2 : Measurable fun r : D3 × D3 => rate (dir S r.1) := by
      have hl : Measurable fun r : D3 × D3 => lam S r.1 := (measurable_lam S).comp measurable_fst
      unfold rate dir
      exact Measurable.ite (measurable_fst.snd.fst (measurableSet_singleton true)) hl
        (hl.add_const 1)
    exact ((measurable_K S).mul (h1.pow_const 2)).div
      ((measurable_zed.comp measurable_fst).mul h2)
  q_nonneg := fun w w' => div_nonneg (mul_nonneg (K_nonneg S w w') (sq_nonneg _))
    (mul_pos (zed_pos w) (rate_dir_pos S w)).le

/-! ### One collision -/

/-- The reflected direction for the normal `m`. -/
noncomputable def reflOf (w : D3) (m : ℝ × ℝ) : D3 :=
  (w.1, decide (0 < cZ (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2),
    reflectMap (-w.2.2.1) (-w.2.2.2) (-wz w) m)

/-- The refracted direction for the normal `m`, in the other side's frame. -/
noncomputable def refrOf (w : D3) (m : ℝ × ℝ) : D3 :=
  (!w.1, decide (tZ (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2 < 0),
    refractMap (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w) m)

/-- `from·h`. -/
noncomputable def cosv (w : D3) (m : ℝ × ℝ) : ℝ := tdot (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2

theorem measurable_reflOf (w : D3) : Measurable (reflOf w) := by
  refine measurable_const.prodMk (Measurable.prodMk ?_ ?_)
  · exact (measurable_of_countable fun b : Bool => b).comp
      (measurable_to_bool (by
        have : (fun m : ℝ × ℝ => decide (0 < cZ (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2)) ⁻¹' {true} =
            {m | 0 < cZ (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2} := by ext; simp
        rw [this]
        exact measurableSet_lt measurable_const (measurable_cZ _ _ _)))
  · unfold reflectMap cX cY tdot Nz; fun_prop

theorem measurable_refrOf (w : D3) : Measurable (refrOf S w) := by
  refine measurable_const.prodMk (Measurable.prodMk ?_ ?_)
  · refine measurable_to_bool ?_
    have : (fun m : ℝ × ℝ => decide (tZ (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2 < 0)) ⁻¹'
        {true} = {m | tZ (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2 < 0} := by ext; simp
    rw [this]
    exact measurableSet_lt (by unfold tZ mm kk tdot Nz; fun_prop) measurable_const
  · unfold refractMap tX tY mm kk tdot Nz; fun_prop

/-- Refractions exactly onto the horizon are a null set of normals. -/
theorem horizon_null {η a b c : ℝ} (hη : 0 < η) (hη1 : η ≠ 1) :
    volume {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < kk η a b c p.1 p.2 ∧
      tZ η a b c p.1 p.2 = 0} = 0 := by
  set α := 1 - η ^ 2 + 2 * η ^ 2 * c ^ 2 with hα
  set P : ℝ → ℝ → ℝ := fun x y => (α * (1 - x * x - y * y) - η ^ 2 * c ^ 2) ^ 2 -
    4 * η ^ 4 * c ^ 2 * (1 - x * x - y * y) * (a * x + b * y) ^ 2 with hP
  have hzero : {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2 ∧ 0 < kk η a b c p.1 p.2 ∧
      tZ η a b c p.1 p.2 = 0} ⊆ {p | P p.1 p.2 = 0} := by
    rintro ⟨x, y⟩ ⟨hd, hk, hz⟩
    simp only [] at hd hk hz
    have hN : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
    have hs : Real.sqrt (kk η a b c x y) ^ 2 = 1 - η ^ 2 * (1 - tdot a b c x y ^ 2) := by
      rw [Real.sq_sqrt hk.le]; rfl
    have ht : tdot a b c x y = a * x + b * y + c * Nz x y := rfl
    unfold tZ mm at hz
    have h1 : Real.sqrt (kk η a b c x y) * Nz x y = η * (tdot a b c x y * Nz x y - c) := by
      linear_combination (-1 : ℝ) * hz
    have h2 : (1 - η ^ 2 * (1 - tdot a b c x y ^ 2)) * (Nz x y * Nz x y) =
        η ^ 2 * (tdot a b c x y * Nz x y - c) ^ 2 := by
      rw [← hs]
      linear_combination (Real.sqrt (kk η a b c x y) * Nz x y + η * (tdot a b c x y * Nz x y - c)) * h1
    have h3 : α * (Nz x y * Nz x y) - η ^ 2 * c ^ 2 =
        -(2 * η ^ 2 * c * Nz x y * (a * x + b * y)) := by
      rw [ht] at h2
      linear_combination h2
    show (α * (1 - x * x - y * y) - η ^ 2 * c ^ 2) ^ 2 -
      4 * η ^ 4 * c ^ 2 * (1 - x * x - y * y) * (a * x + b * y) ^ 2 = 0
    rw [← hN, h3]; ring
  have hfin : ∀ x : ℝ, {y : ℝ | P x y = 0}.Finite := by
    intro x
    let Q : Polynomial ℝ := (Polynomial.C α * (Polynomial.C (1 - x * x) - Polynomial.X ^ 2) -
        Polynomial.C (η ^ 2 * c ^ 2)) ^ 2 -
      Polynomial.C (4 * η ^ 4 * c ^ 2) * (Polynomial.C (1 - x * x) - Polynomial.X ^ 2) *
        (Polynomial.C (a * x) + Polynomial.C b * Polynomial.X) ^ 2
    have hev : ∀ y : ℝ, Q.eval y = P x y := by
      intro y; simp [Q, hP]; ring
    have hne : Q ≠ 0 := by
      intro h0
      have e : ∀ y : ℝ, P x y = 0 := fun y => by rw [← hev, h0]; simp
      have h4 : P x 0 - 4 * P x 1 + 6 * P x 2 - 4 * P x 3 + P x 4 =
          24 * (α ^ 2 + 4 * η ^ 4 * c ^ 2 * b ^ 2) := by simp only [hP]; ring
      rw [e 0, e 1, e 2, e 3, e 4] at h4
      have h5 : 0 ≤ 4 * η ^ 4 * c ^ 2 * b ^ 2 := by positivity
      have hα0 : α = 0 := by
        have : α ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have hc0 : c ≠ 0 := by
        intro hc
        rw [hα, hc] at hα0
        have : (η - 1) * (η + 1) = 0 := by linear_combination -hα0
        rcases mul_eq_zero.1 this with h | h
        · exact hη1 (by linarith)
        · linarith
      have hb0 : b = 0 := by
        have h6 : 4 * η ^ 4 * c ^ 2 * b ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg α]) h5
        have h7 : 4 * η ^ 4 * c ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hη.ne')) (pow_ne_zero _ hc0)
        exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left h7)
      have e0 := e 0
      have e1 := e 1
      have hP0 : ∀ y, P x y = η ^ 4 * c ^ 4 - 4 * η ^ 4 * c ^ 2 * (1 - x * x - y * y) * (a * x) ^ 2 := by
        intro y; simp only [hP, hα0, hb0]; ring
      rw [hP0] at e0 e1
      have h8 : 4 * η ^ 4 * c ^ 2 * (a * x) ^ 2 = 0 := by linear_combination e1 - e0
      have h9 : (a * x) ^ 2 = 0 := (mul_eq_zero.1 h8).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hη.ne')) (pow_ne_zero _ hc0))
      rw [h9, mul_zero, sub_zero] at e0
      exact mul_ne_zero (pow_ne_zero _ hη.ne') (pow_ne_zero _ hc0) e0
    refine (Polynomial.finite_setOf_isRoot hne).subset fun y hy => ?_
    simp only [mem_setOf_eq, Polynomial.IsRoot.def, hev] at hy ⊢
    exact hy
  have hS : MeasurableSet {p : ℝ × ℝ | P p.1 p.2 = 0} :=
    measurableSet_eq_fun (by simp only [hP]; fun_prop) measurable_const
  have hnull : volume {p : ℝ × ℝ | P p.1 p.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
    exact Filter.Eventually.of_forall fun x => (hfin x).measure_zero _
  exact measure_mono_null hzero hnull

/-- One hemisphere of `∫ q g`, when `q` is `dens` on the image `I` and zero off it. -/
private theorem hemi {I : Set (ℝ × ℝ)} (hI : MeasurableSet I)
    (hsub : I ⊆ {p | 0 < 1 - p.1 * p.1 - p.2 * p.2}) (f dens h : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) (hh : Measurable h) (hon : ∀ p ∈ I, p ≠ 0 → f p = dens p)
    (hoff : ∀ p, 0 < 1 - p.1 * p.1 - p.2 * p.2 → p ≠ 0 → p ∉ I → f p = 0) :
    ∫⁻ p, f p * h p ∂dm = ∫⁻ p in I, wCz p * (dens p * h p) := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  unfold dm
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_wCz (hf.fun_mul hh)]
  have h0 : ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have e : ∀ᵐ p ∂volume.restrict {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2},
      (wCz * fun p => f p * h p) p = I.indicator (fun p => wCz p * (dens p * h p)) p := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae h0] with p hp hp0
    by_cases hm : p ∈ I
    · rw [indicator_of_mem hm, Pi.mul_apply, hon p hm hp0]
    · rw [indicator_of_notMem hm, Pi.mul_apply, hoff p hp hp0 hm, zero_mul, mul_zero]
  rw [lintegral_congr_ae e, lintegral_indicator hI, Measure.restrict_restrict hI,
    inter_eq_self_of_subset_left hsub]

private theorem good_of {p : ℝ × ℝ} (h : 0 < 1 - p.1 * p.1 - p.2 * p.2) (h0 : p ≠ 0) : Good p := by
  refine ⟨h, ?_⟩
  by_contra hc
  rw [not_lt] at hc
  have a : p.1 * p.1 = 0 := le_antisymm (by nlinarith [mul_self_nonneg p.2]) (mul_self_nonneg _)
  have b : p.2 * p.2 = 0 := le_antisymm (by nlinarith [mul_self_nonneg p.1]) (mul_self_nonneg _)
  exact h0 (Prod.ext (mul_self_eq_zero.1 a) (mul_self_eq_zero.1 b))

theorem view {w : D3} (hw : Good w.2.2) :
    (-w.2.2.1) * (-w.2.2.1) + (-w.2.2.2) * (-w.2.2.2) + (-wz w) * (-wz w) = 1 ∧
      Wv S.a (-w.2.2.1) (-w.2.2.2) (-wz w) = len S w ∧ 0 < len S w + -wz w := by
  refine ⟨by simp only [neg_mul_neg]; exact unit_w hw, ?_, ?_⟩
  · unfold len Wv; simp only [neg_mul_neg]
  · have := abs_lt_len S hw
    linarith [le_abs_self (wz w)]

/-- `q` for a reflection is `F D / (2 (W + v_z))`, and for a refraction the density of
`refract_direction`. -/
private theorem q_of_K {w w' : D3} (hw : Good w.2.2) :
    q S w w' = K S w w' * S.n w'.1 ^ 2 / ((len S w - wz w) / 2) := by
  unfold q; rw [mul_comm (zed w), rate_zed S hw]

/-- The reflected directions: `q` on one hemisphere of the same side. -/
private theorem q_refl {w : D3} (hw : Good w.2.2) (h : Bool) (p : ℝ × ℝ)
    (hd : 0 < 1 - p.1 * p.1 - p.2 * p.2) (hp : p ≠ 0) (m : ℝ × ℝ)
    (hm : 0 < 1 - m.1 * m.1 - m.2 * m.2)
    (ht : 0 < cosv w m)
    (hr : reflectMap (-w.2.2.1) (-w.2.2.2) (-wz w) m = p)
    (hz : cZ (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2 = wz (w.1, h, p)) :
    q S w (w.1, h, p) = reflDens (Fr S w.1) S.a (-w.2.2.1) (-w.2.2.2) (-wz w) m := by
  obtain ⟨hu, hW, hWz⟩ := view S hw
  obtain ⟨mx, my⟩ := m
  obtain ⟨px, py⟩ := p
  simp only [reflectMap, Prod.mk.injEq] at hr hm hz
  unfold cosv at ht
  simp only [] at ht
  set t := tdot (-w.2.2.1) (-w.2.2.2) (-wz w) mx my with htdef
  set N := Nz mx my with hNdef
  have hN : 0 < N := Real.sqrt_pos.2 hm
  have hNs : N * N = 1 - mx * mx - my * my := Real.mul_self_sqrt hm.le
  have d1 : px - w.2.2.1 = 2 * t * mx := by rw [← hr.1]; unfold cX; rw [← htdef]; ring
  have d2 : py - w.2.2.2 = 2 * t * my := by rw [← hr.2]; unfold cY; rw [← htdef]; ring
  have d3 : wz (w.1, h, (px, py)) - wz w = 2 * t * N := by
    rw [← hz]; unfold cZ; rw [← htdef, ← hNdef]; ring
  have hG : Good (px, py) := good_of hd hp
  have hL : Real.sqrt (2 * t * mx * (2 * t * mx) + 2 * t * my * (2 * t * my) +
      2 * t * N * (2 * t * N)) = 2 * t := by
    rw [show 2 * t * mx * (2 * t * mx) + 2 * t * my * (2 * t * my) + 2 * t * N * (2 * t * N) =
      (2 * t) * (2 * t) by linear_combination (4 * t * t) * hNs]
    exact Real.sqrt_mul_self (by linarith)
  have h2t : (2 * t) ≠ 0 := by positivity
  have hpos : 0 < 2 * t * N := by positivity
  rw [q_of_K S hw]
  have hK : K S w (w.1, h, (px, py)) =
      Fr S w.1 t * MtlxSpec.ggxD S.a S.a mx my N / (4 * S.n w.1 ^ 2) := by
    unfold K
    rw [if_pos ⟨hw, hG⟩, if_pos rfl]
    unfold Kr
    simp only []
    rw [d1, d2, d3, hL, if_pos hpos, show 2 * t / 2 = t by ring,
      mul_div_cancel_left₀ mx h2t, mul_div_cancel_left₀ my h2t, mul_div_cancel_left₀ N h2t]
  rw [hK]
  unfold reflDens
  have e : (-w.2.2.1) * mx + (-w.2.2.2) * my + (-wz w) * N = t := rfl
  simp only [← hNdef, e, hW]
  have h1 := (S.hn w.1).ne'
  have h2 : len S w - wz w ≠ 0 := by
    have : len S w + -wz w = len S w - wz w := by ring
    rw [this] at hWz; exact hWz.ne'
  rw [show len S w + -wz w = len S w - wz w by ring]
  field_simp
  ring

/-- No reflection off any normal: `q = 0`. -/
private theorem q_refl_off {w : D3} (hw : Good w.2.2) (h : Bool) (p : ℝ × ℝ)
    (hd : 0 < 1 - p.1 * p.1 - p.2 * p.2) (hp : p ≠ 0) (hq : q S w (w.1, h, p) ≠ 0) :
    ∃ m : ℝ × ℝ, 0 < 1 - m.1 * m.1 - m.2 * m.2 ∧ 0 < cosv w m ∧
      reflectMap (-w.2.2.1) (-w.2.2.2) (-wz w) m = p ∧
      cZ (-w.2.2.1) (-w.2.2.2) (-wz w) m.1 m.2 = wz (w.1, h, p) := by
  have hG : Good p := good_of hd hp
  have u := unit_w hw
  have u' := unit_w (w := (w.1, h, p)) hG
  have hK : K S w (w.1, h, p) ≠ 0 := fun h0 => hq (by unfold q; rw [h0, zero_mul, zero_div])
  unfold K at hK
  rw [if_pos ⟨hw, hG⟩, if_pos rfl] at hK
  unfold Kr at hK
  simp only [] at hK u'
  obtain ⟨px, py⟩ := p
  set Z := wz (w.1, h, (px, py)) with hZ
  set d1 := px - w.2.2.1 with hd1
  set d2 := py - w.2.2.2 with hd2
  set d3 := Z - wz w with hd3
  have h3 : 0 < d3 := by
    by_contra hc; rw [if_neg hc] at hK; exact hK rfl
  have hS : 0 < d1 * d1 + d2 * d2 + d3 * d3 := by
    nlinarith [mul_self_nonneg d1, mul_self_nonneg d2, mul_pos h3 h3]
  have hL := Real.sqrt_pos.2 hS
  have hLs := Real.mul_self_sqrt hS.le
  generalize Real.sqrt (d1 * d1 + d2 * d2 + d3 * d3) = L at hL hLs
  have hLne := hL.ne'
  have hm : 1 - d1 / L * (d1 / L) - d2 / L * (d2 / L) = (d3 / L) * (d3 / L) := by
    field_simp
    linear_combination hLs
  have hm0 : 0 < 1 - d1 / L * (d1 / L) - d2 / L * (d2 / L) := by
    rw [hm]; exact mul_pos (div_pos h3 hL) (div_pos h3 hL)
  have hN : Nz (d1 / L) (d2 / L) = d3 / L := by
    unfold Nz; rw [hm]; exact Real.sqrt_mul_self (div_pos h3 hL).le
  have ht : tdot (-w.2.2.1) (-w.2.2.2) (-wz w) (d1 / L) (d2 / L) = L / 2 := by
    unfold tdot
    rw [hN]
    field_simp
    have : d1 * d1 + d2 * d2 + d3 * d3 = -2 * (w.2.2.1 * d1 + w.2.2.2 * d2 + wz w * d3) := by
      rw [hd1, hd2, hd3]; linear_combination u' - u
    linear_combination (-1 : ℝ) * hLs.trans this
  refine ⟨(d1 / L, d2 / L), hm0, ?_, ?_, ?_⟩
  · unfold cosv; simp only []; rw [ht]; positivity
  · simp only [reflectMap, cX, cY]
    rw [ht]
    refine Prod.ext ?_ ?_
    · simp only []; rw [hd1]; field_simp; ring
    · simp only []; rw [hd2]; field_simp; ring
  · simp only [cZ]
    rw [ht, hN, hd3]; field_simp; ring

/-- The refracted directions: `q` on one hemisphere of the other side. -/
private theorem q_refr {w : D3} (hw : Good w.2.2) (h : Bool) (p : ℝ × ℝ)
    (hd : 0 < 1 - p.1 * p.1 - p.2 * p.2) (hp : p ≠ 0) (m : ℝ × ℝ)
    (hm : m ∈ Se (if h then -1 else 1) (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w))
    (hr : refractMap (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w) m = p) :
    q S w (!w.1, h, p) = refrDens (Fr S w.1) (eta S w.1) S.a (-w.2.2.1) (-w.2.2.2) (-wz w) m := by
  obtain ⟨hu, hW, hWz⟩ := view S hw
  obtain ⟨mx, my⟩ := m
  obtain ⟨px, py⟩ := p
  obtain ⟨hmd, ht, hk, he⟩ := hm
  simp only [refractMap, Prod.mk.injEq] at hr hmd ht hk he
  set η := eta S w.1 with hη
  set t := tdot (-w.2.2.1) (-w.2.2.2) (-wz w) mx my with htdef
  set N := Nz mx my with hNdef
  have hN : 0 < N := Real.sqrt_pos.2 hmd
  have hNs : N * N = 1 - mx * mx - my * my := Real.mul_self_sqrt hmd.le
  have hG : Good (px, py) := good_of hd hp
  set Z := wz (!w.1, h, (px, py)) with hZ
  have u' := unit_w (w := (!w.1, h, (px, py))) hG
  simp only [← hZ] at u'
  have uT := refract_unit (η := η) hu hmd hk.le
  have hZT : tZ η (-w.2.2.1) (-w.2.2.2) (-wz w) mx my = -Z := by
    rw [hr.1, hr.2] at uT
    have hsq : tZ η (-w.2.2.1) (-w.2.2.2) (-wz w) mx my ^ 2 = (-Z) ^ 2 := by
      rw [neg_sq]; nlinarith [u', uT]
    have hPN : 0 < Nz px py := Real.sqrt_pos.2 hd
    have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    cases h
    · have h1 : Z = -Nz px py := by rw [hZ]; rfl
      simp only [Bool.false_eq_true, if_false, one_mul] at he
      rw [abs_of_pos he, h1, neg_neg, abs_of_pos hPN] at this
      rw [h1, neg_neg]; exact this
    · have h1 : Z = Nz px py := by rw [hZ]; rfl
      simp only [if_true, neg_mul, one_mul, Left.neg_pos_iff] at he
      rw [abs_of_neg he, h1, abs_neg, abs_of_pos hPN] at this
      rw [h1]; linarith
  set M := mm η (-w.2.2.1) (-w.2.2.2) (-wz w) mx my with hM
  set c := Real.sqrt (kk η (-w.2.2.1) (-w.2.2.2) (-wz w) mx my) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 hk
  have hMdef : M = η * t - c := rfl
  have hMne : M ≠ 0 := by
    obtain ⟨σ, hσ, hση⟩ := exists_sigma (eta_ne S w.1)
    intro h0
    have := sigma_mm_pos (eta_pos S w.1) hσ hση ht hk
    rw [← hM, h0, mul_zero] at this; exact lt_irrefl _ this
  have hn := S.hn w.1
  have hn' := S.hn (!w.1)
  have hηn : S.n (!w.1) * η = S.n w.1 := by
    rw [hη]; unfold eta; field_simp
  have g1 : S.n (!w.1) * px - S.n w.1 * w.2.2.1 = S.n (!w.1) * M * mx := by
    rw [← hr.1, ← hηn]; unfold tX; rw [← hM]; ring
  have g2 : S.n (!w.1) * py - S.n w.1 * w.2.2.2 = S.n (!w.1) * M * my := by
    rw [← hr.2, ← hηn]; unfold tY; rw [← hM]; ring
  have g3 : -(S.n (!w.1) * Z) - S.n w.1 * wz w = S.n (!w.1) * M * N := by
    have : Z = -(M * N - η * -wz w) := by
      have h0 : tZ η (-w.2.2.1) (-w.2.2.2) (-wz w) mx my = M * N - η * -wz w := rfl
      linarith
    rw [this, ← hηn]; ring
  have hg30 : S.n (!w.1) * M * N ≠ 0 := mul_ne_zero (mul_ne_zero hn'.ne' hMne) hN.ne'
  have hL : Real.sqrt (S.n (!w.1) * M * mx * (S.n (!w.1) * M * mx) +
      S.n (!w.1) * M * my * (S.n (!w.1) * M * my) + S.n (!w.1) * M * N * (S.n (!w.1) * M * N)) =
      S.n (!w.1) * |M| := by
    rw [show S.n (!w.1) * M * mx * (S.n (!w.1) * M * mx) +
      S.n (!w.1) * M * my * (S.n (!w.1) * M * my) + S.n (!w.1) * M * N * (S.n (!w.1) * M * N) =
      (S.n (!w.1) * M) ^ 2 by linear_combination (S.n (!w.1) * M) ^ 2 * hNs,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hn']
  have hsign : ∀ v : ℝ, (if 0 < S.n (!w.1) * M * N then (1 : ℝ) else -1) * (S.n (!w.1) * M * v) /
      (S.n (!w.1) * |M|) = v := by
    intro v
    have h1 := hn'.ne'
    rcases lt_or_gt_of_ne hMne with h | h
    · have : ¬ 0 < S.n (!w.1) * M * N :=
        not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn'.le h.le) hN.le)
      rw [if_neg this, abs_of_neg h]
      field_simp
    · rw [if_pos (by positivity), abs_of_pos h]
      field_simp
  have hcos : -(w.2.2.1 * mx + w.2.2.2 * my + wz w * N) = t := by
    rw [htdef]; unfold tdot; rw [← hNdef]; ring
  have hct : -(mx * px + my * py + N * -Z) = c := by
    have := refract_dot (η := η) (a := -w.2.2.1) (b := -w.2.2.2) (c₀ := -wz w) hmd
    rw [hr.1, hr.2, hZT, ← hNdef, ← hc] at this
    linarith
  rw [q_of_K S hw]
  have hK : K S w (!w.1, h, (px, py)) =
      (1 - Fr S w.1 t) * MtlxSpec.ggxD S.a S.a mx my N * t * c / (S.n (!w.1) * |M|) ^ 2 := by
    unfold K
    have hne : ¬ (!w.1) = w.1 := by cases w.1 <;> simp
    rw [if_pos ⟨hw, hG⟩, if_neg hne]
    unfold Kt Kg
    simp only [← hZ]
    rw [g1, g2, g3, hL, hsign mx, hsign my, hsign N, hcos, hct, if_pos ⟨hg30, ht, hc0⟩]
  rw [hK]
  unfold refrDens
  have e : (-w.2.2.1) * mx + (-w.2.2.2) * my + (-wz w) * N = t := rfl
  simp only [← hNdef, e, hW, ← hM, ← hc]
  have h1 := hn'.ne'
  have h2 : len S w - wz w ≠ 0 := by
    have : len S w + -wz w = len S w - wz w := by ring
    rw [this] at hWz; exact hWz.ne'
  have h3 : |M| ≠ 0 := abs_ne_zero.2 hMne
  rw [show len S w + -wz w = len S w - wz w by ring, mul_pow, sq_abs]
  field_simp

/-- No refraction through any normal: `q = 0`. -/
private theorem q_refr_off {w : D3} (hw : Good w.2.2) (h : Bool) (p : ℝ × ℝ)
    (hd : 0 < 1 - p.1 * p.1 - p.2 * p.2) (hp : p ≠ 0) (hq : q S w (!w.1, h, p) ≠ 0) :
    ∃ m ∈ Se (if h then -1 else 1) (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w),
      refractMap (eta S w.1) (-w.2.2.1) (-w.2.2.2) (-wz w) m = p := by
  have hG : Good p := good_of hd hp
  have u := unit_w hw
  have u' := unit_w (w := (!w.1, h, p)) hG
  have hK : K S w (!w.1, h, p) ≠ 0 := fun h0 => hq (by unfold q; rw [h0, zero_mul, zero_div])
  have hne : ¬ (!w.1) = w.1 := by cases w.1 <;> simp
  unfold K at hK
  rw [if_pos ⟨hw, hG⟩, if_neg hne] at hK
  unfold Kt Kg at hK
  obtain ⟨px, py⟩ := p
  simp only [] at hK u'
  set Z := wz (!w.1, h, (px, py)) with hZ
  set n := S.n w.1 with hndef
  set n' := S.n (!w.1) with hn'def
  have hn : 0 < n := S.hn w.1
  have hn' : 0 < n' := S.hn (!w.1)
  set g1 := n' * px - n * w.2.2.1 with hg1
  set g2 := n' * py - n * w.2.2.2 with hg2
  set g3 := -(n' * Z) - n * wz w with hg3
  set L := Real.sqrt (g1 * g1 + g2 * g2 + g3 * g3) with hLdef
  set e : ℝ := if 0 < g3 then 1 else -1 with he
  set m1 := e * g1 / L with hm1
  set m2 := e * g2 / L with hm2
  set m3 := e * g3 / L with hm3
  set c := -(w.2.2.1 * m1 + w.2.2.2 * m2 + wz w * m3) with hc
  set ct := -(m1 * px + m2 * py + m3 * -Z) with hct
  have hcond : g3 ≠ 0 ∧ 0 < c ∧ 0 < ct := by
    by_contra hcn; rw [if_neg hcn] at hK; exact hK rfl
  obtain ⟨h3, hc0, hct0⟩ := hcond
  have hL2 : 0 < g1 * g1 + g2 * g2 + g3 * g3 := by
    nlinarith [mul_self_nonneg g1, mul_self_nonneg g2, mul_self_pos.2 h3]
  have hL : 0 < L := Real.sqrt_pos.2 hL2
  have hLs : L * L = g1 * g1 + g2 * g2 + g3 * g3 := Real.mul_self_sqrt hL2.le
  have hLne := hL.ne'
  have he2 : e * e = 1 := by rw [he]; split_ifs <;> ring
  have hm3p : 0 < m3 := by
    rw [hm3]
    refine div_pos ?_ hL
    rw [he]
    rcases lt_or_gt_of_ne h3 with h | h
    · rw [if_neg (not_lt.2 h.le)]; linarith
    · rw [if_pos h]; linarith
  have hm : m1 * m1 + m2 * m2 + m3 * m3 = 1 := by
    have : m1 * m1 + m2 * m2 + m3 * m3 = e * e * (g1 * g1 + g2 * g2 + g3 * g3) / (L * L) := by
      rw [hm1, hm2, hm3]; field_simp
    rw [this, he2, ← hLs, one_mul, div_self (mul_ne_zero hLne hLne)]
  have hmd : 1 - m1 * m1 - m2 * m2 = m3 * m3 := by linear_combination -hm
  have hN : Nz m1 m2 = m3 := by
    unfold Nz; rw [hmd]; exact Real.sqrt_mul_self hm3p.le
  set η := eta S w.1 with hη
  have hηn : η = n / n' := rfl
  set lam := e * L / n' with hlam
  have key : ∀ g t v m : ℝ, g = n' * t - n * v → m = e * g / L → t = lam * m + η * v := by
    intro g t v m hg hm
    have : lam * m = g / n' := by
      rw [hlam, hm]; field_simp
      linear_combination g * he2
    rw [this, hg, hηn]; field_simp; ring
  have t1 := key g1 px w.2.2.1 m1 hg1 hm1
  have t2 := key g2 py w.2.2.2 m2 hg2 hm2
  have t3 := key g3 (-Z) (wz w) m3 (by rw [hg3]; ring) hm3
  have htd : tdot (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2 = c := by
    unfold tdot; rw [hN, hc]; ring
  have hct' : ct = -lam + η * c := by
    rw [hct, t1, t2, t3, hc]; linear_combination (-lam) * hm
  have hk : kk η (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2 = ct ^ 2 := by
    have h1 : (lam * m1 + η * w.2.2.1) * (lam * m1 + η * w.2.2.1) +
        (lam * m2 + η * w.2.2.2) * (lam * m2 + η * w.2.2.2) +
        (lam * m3 + η * wz w) * (lam * m3 + η * wz w) = 1 := by
      rw [← t1, ← t2, ← t3, neg_mul_neg]; exact u'
    have hmw : m1 * w.2.2.1 + m2 * w.2.2.2 + m3 * wz w = -c := by rw [hc]; ring
    have h2 : lam ^ 2 - 2 * η * lam * c + η ^ 2 = 1 := by
      linear_combination h1 - lam ^ 2 * hm - η ^ 2 * u - 2 * lam * η * hmw
    unfold kk
    rw [htd, hct']; linear_combination -h2
  have hmm : mm η (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2 = lam := by
    unfold mm
    rw [htd, hk, Real.sqrt_sq hct0.le, hct']; ring
  have hX : tX η (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2 = px := by
    unfold tX; rw [hmm, t1]; ring
  have hY : tY η (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2 = py := by
    unfold tY; rw [hmm, t2]; ring
  have hT : tZ η (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2 = -Z := by
    unfold tZ; rw [hmm, hN, t3]; ring
  refine ⟨(m1, m2), ⟨?_, ?_, ?_, ?_⟩, Prod.ext hX hY⟩
  · show 0 < 1 - m1 * m1 - m2 * m2
    rw [hmd]; exact mul_pos hm3p hm3p
  · show 0 < tdot (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2
    rw [htd]; exact hc0
  · show 0 < kk η (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2
    rw [hk]; exact pow_pos hct0 2
  · show 0 < (if h then (-1 : ℝ) else 1) * tZ η (-w.2.2.1) (-w.2.2.2) (-wz w) m1 m2
    have hPN : 0 < Nz px py := Real.sqrt_pos.2 hd
    rw [hT]
    cases h
    · have h1 : Z = -Nz px py := by rw [hZ]; rfl
      simp only [Bool.false_eq_true, if_false, one_mul, h1, neg_neg]; exact hPN
    · have h1 : Z = Nz px py := by rw [hZ]; rfl
      simp only [if_true, h1, neg_mul_neg, one_mul]; exact hPN

/-- The integral over `q`, split into the four hemispheres. -/
private theorem lintegral_mu (f : D3 → ℝ≥0∞) (hf : Measurable f) (s : Bool) :
    ∫⁻ w, f w ∂μ =
      ((∫⁻ p, f (s, true, p) ∂dm) + ∫⁻ p, f (s, false, p) ∂dm) +
        ((∫⁻ p, f (!s, true, p) ∂dm) + ∫⁻ p, f (!s, false, p) ∂dm) := by
  have hb : ∀ (g : Bool → ℝ≥0∞) (c : Bool), ∫⁻ b, g b ∂Measure.count = g c + g (!c) := by
    intro g c
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool]
    cases c
    · exact add_comm _ _
    · rfl
  have inner : ∀ c : Bool, ∫⁻ r : Bool × (ℝ × ℝ), f (c, r)
      ∂(Measure.count : Measure Bool).prod dm =
      (∫⁻ p, f (c, true, p) ∂dm) + ∫⁻ p, f (c, false, p) ∂dm := by
    intro c
    rw [lintegral_prod _ (by exact (hf.comp measurable_prodMk_left).aemeasurable), hb _ true]
    rfl
  unfold μ
  rw [lintegral_prod _ hf.aemeasurable, hb _ s, inner, inner]

/-- SPEC: MaterialX.PBRSpec.md L319-330. **One collision.** Drawing the normal and then reflecting
with probability `F`, else refracting, is the integral against `q`. -/
theorem step_law {w : D3} (hw : Good w.2.2) (g : D3 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ m in Sv (-w.2.2.1) (-w.2.2.2) (-wz w),
        ENNReal.ofReal (vndfXY S.a (-w.2.2.1) (-w.2.2.2) (-wz w) m) *
          (ENNReal.ofReal (Fr S w.1 (cosv w m)) * g (reflOf w m) +
            ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) * g (refrOf S w m)) =
      ∫⁻ w', ENNReal.ofReal (q S w w') * g w' ∂μ := by
  obtain ⟨hu, hW, hWz0⟩ := view S hw
  set vx := -w.2.2.1 with hvx
  set vy := -w.2.2.2 with hvy
  set vz := -wz w with hvz
  have hWz : 0 < Wv S.a vx vy vz + vz := by rw [hW]; exact hWz0
  set η := eta S w.1 with hη
  set V : ℝ × ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal (vndfXY S.a vx vy vz m) with hV
  have hVm : Measurable V := by
    rw [hV]; unfold vndfXY Nz; fun_prop
  have hcos : Measurable (cosv w) := by unfold cosv tdot Nz; fun_prop
  have hF : Measurable fun m => ENNReal.ofReal (Fr S w.1 (cosv w m)) :=
    (measurable_Fr S w.1 hcos).ennreal_ofReal
  have hF' : Measurable fun m => ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) :=
    (measurable_const.sub (measurable_Fr S w.1 hcos)).ennreal_ofReal
  have hgr : Measurable fun m => g (reflOf w m) := hg.comp (measurable_reflOf w)
  have hgt : Measurable fun m => g (refrOf S w m) := hg.comp (measurable_refrOf S w)
  have hqm : Measurable fun w' => ENNReal.ofReal (q S w w') :=
    ((data S).q_meas.comp measurable_prodMk_left).ennreal_ofReal
  have hslice : ∀ (s h : Bool), Measurable fun p : ℝ × ℝ => ((s, h, p) : D3) := fun s h =>
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  -- images lie in the disk
  have disk_of : ∀ (x y z : ℝ), x ^ 2 + y ^ 2 + z ^ 2 = 1 → z ≠ 0 → 0 < 1 - x * x - y * y := by
    intro x y z h hz
    nlinarith [mul_self_pos.2 hz]
  have mono : ∀ (s : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ), MeasurableSet s → Measurable f →
      InjOn f s → MeasurableSet (f '' s) := fun s f hs hf hi =>
    hs.image_of_measurable_injOn hf hi
  have hrm : Measurable (reflectMap vx vy vz) := by unfold reflectMap cX cY tdot Nz; fun_prop
  have htm : Measurable (refractMap η vx vy vz) := by
    unfold refractMap tX tY mm kk tdot Nz; fun_prop
  -- reflection
  have refl : ∀ (h : Bool) (A : Set (ℝ × ℝ)), MeasurableSet A → InjOn (reflectMap vx vy vz) A →
      (∀ m ∈ A, 0 < 1 - m.1 * m.1 - m.2 * m.2 ∧ 0 < cosv w m ∧
        cZ vx vy vz m.1 m.2 = wz (w.1, h, reflectMap vx vy vz m) ∧ cZ vx vy vz m.1 m.2 ≠ 0) →
      (∀ m : ℝ × ℝ, 0 < 1 - m.1 * m.1 - m.2 * m.2 → 0 < cosv w m →
        0 < 1 - (reflectMap vx vy vz m).1 * (reflectMap vx vy vz m).1 -
          (reflectMap vx vy vz m).2 * (reflectMap vx vy vz m).2 →
        cZ vx vy vz m.1 m.2 = wz (w.1, h, reflectMap vx vy vz m) → m ∈ A) →
      ∀ (inv : ℝ × ℝ → ℝ × ℝ), (∀ m ∈ A, inv (reflectMap vx vy vz m) = m) →
      ∫⁻ p, ENNReal.ofReal (q S w (w.1, h, p)) * g (w.1, h, p) ∂dm =
        ∫⁻ p in reflectMap vx vy vz '' A,
          wCz p * (ENNReal.ofReal (reflDens (Fr S w.1) S.a vx vy vz (inv p)) * g (w.1, h, p)) := by
    intro h A hA hinj hfacts hmem inv hinv
    refine hemi (mono A _ hA hrm hinj) ?_ _ _ _ (hqm.comp (hslice _ _)) (hg.comp (hslice _ _)) ?_ ?_
    · rintro p ⟨m, hm, rfl⟩
      obtain ⟨hmd, _, _, hz⟩ := hfacts m hm
      exact disk_of _ _ _ (reflect_unit hu hmd) hz
    · rintro p ⟨m, hm, rfl⟩ hp0
      obtain ⟨hmd, hc, hz, hz0⟩ := hfacts m hm
      rw [hinv m hm, q_refl S hw h _ (disk_of _ _ _ (reflect_unit hu hmd) hz0) hp0 m hmd hc rfl hz]
    · intro p hd hp0 hni
      by_contra hne
      have hq0 : q S w (w.1, h, p) ≠ 0 := fun h0 => hne (by rw [h0, ENNReal.ofReal_zero])
      obtain ⟨m, hmd, hc, hr, hz⟩ := q_refl_off S hw h p hd hp0 hq0
      rw [← hvx, ← hvy, ← hvz] at hr hz
      refine hni ⟨m, hmem m hmd hc (by rw [hr]; exact hd) (by rw [hr]; exact hz), hr⟩
  have hNpos : ∀ p : ℝ × ℝ, 0 < 1 - p.1 * p.1 - p.2 * p.2 → 0 < Nz p.1 p.2 :=
    fun p hp => Real.sqrt_pos.2 hp
  have up : ∫⁻ p, ENNReal.ofReal (q S w (w.1, true, p)) * g (w.1, true, p) ∂dm =
      ∫⁻ m in Sp vx vy vz, V m * (ENNReal.ofReal (Fr S w.1 (cosv w m)) * g (reflOf w m)) := by
    rw [refl true (Sp vx vy vz) (measurableSet_Sp _ _ _) (injOn_Sp hu) ?_ ?_ (hvp vx vy vz) ?_,
      reflect_up (Fr_nonneg S w.1) S.ha hWz hu (fun p => g (w.1, true, p))]
    · refine setLIntegral_congr_fun (measurableSet_Sp _ _ _) fun m hm => ?_
      have : reflOf w m = (w.1, true, reflectMap vx vy vz m) := by
        unfold reflOf; rw [← hvx, ← hvy, ← hvz, decide_eq_true hm.2.2]
      rw [this]; rfl
    · rintro m ⟨hmd, ht, hz⟩
      refine ⟨hmd, ht, ?_, hz.ne'⟩
      show _ = Nz (reflectMap vx vy vz m).1 (reflectMap vx vy vz m).2
      exact (sqrt_R_pos hu hmd hz).symm.trans (by unfold Nz reflectMap; simp only []; congr 1; ring)
    · intro m hmd hc hd' hz
      refine ⟨hmd, hc, ?_⟩
      rw [hz]; exact hNpos _ hd'
    · rintro m ⟨hmd, ht, hz⟩
      unfold hvp
      simp only [reflectMap]
      rw [sqrt_R_pos hu hmd hz]
      exact hv_R hmd ht
  have down : ∫⁻ p, ENNReal.ofReal (q S w (w.1, false, p)) * g (w.1, false, p) ∂dm =
      ∫⁻ m in Sm vx vy vz, V m * (ENNReal.ofReal (Fr S w.1 (cosv w m)) * g (reflOf w m)) := by
    rw [refl false (Sm vx vy vz) (measurableSet_Sm _ _ _) (injOn_Sm hu) ?_ ?_ (hvm vx vy vz) ?_,
      reflect_down (Fr_nonneg S w.1) S.ha hWz hu (fun p => g (w.1, false, p))]
    · refine setLIntegral_congr_fun (measurableSet_Sm _ _ _) fun m hm => ?_
      have : reflOf w m = (w.1, false, reflectMap vx vy vz m) := by
        unfold reflOf; rw [← hvx, ← hvy, ← hvz, decide_eq_false (not_lt.2 hm.2.2.le)]
      rw [this]; rfl
    · rintro m ⟨hmd, ht, hz⟩
      refine ⟨hmd, ht, ?_, hz.ne⟩
      show _ = -Nz (reflectMap vx vy vz m).1 (reflectMap vx vy vz m).2
      have := sqrt_R_neg hu hmd hz
      rw [show Nz (reflectMap vx vy vz m).1 (reflectMap vx vy vz m).2 = -cZ vx vy vz m.1 m.2 from
        this ▸ (by unfold Nz reflectMap; simp only []; congr 1; ring), neg_neg]
    · intro m hmd hc hd' hz
      refine ⟨hmd, hc, ?_⟩
      rw [hz]; exact neg_neg_of_pos (hNpos _ hd')
    · rintro m ⟨hmd, ht, hz⟩
      unfold hvm
      simp only [reflectMap]
      rw [sqrt_R_neg hu hmd hz, _root_.neg_neg]
      exact hv_R hmd ht
  -- refraction
  have refr : ∀ (h : Bool) (e : ℝ), e = (if h then -1 else 1) →
      ∫⁻ p, ENNReal.ofReal (q S w (!w.1, h, p)) * g (!w.1, h, p) ∂dm =
        ∫⁻ m in Se e η vx vy vz,
          V m * (ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) * g (refrOf S w m)) := by
    intro h e he
    have he2 : e ^ 2 = 1 := by rw [he]; split_ifs <;> norm_num
    have inj := injOn_Se (e := e) he2 (eta_pos S w.1) (eta_ne S w.1) hu
    have hdisk : ∀ m ∈ Se e η vx vy vz, 0 < 1 - (refractMap η vx vy vz m).1 *
        (refractMap η vx vy vz m).1 - (refractMap η vx vy vz m).2 * (refractMap η vx vy vz m).2 := by
      rintro m ⟨hmd, _, hk, hez⟩
      refine disk_of _ _ (tZ η vx vy vz m.1 m.2) (refract_unit hu hmd hk.le) fun h0 => ?_
      rw [h0, mul_zero] at hez; exact lt_irrefl _ hez
    have A : ∫⁻ p, ENNReal.ofReal (q S w (!w.1, h, p)) * g (!w.1, h, p) ∂dm =
        ∫⁻ p in refractMap η vx vy vz '' Se e η vx vy vz, wCz p *
          (ENNReal.ofReal (refrDens (Fr S w.1) η S.a vx vy vz
            (invFunOn (refractMap η vx vy vz) (Se e η vx vy vz) p)) * g (!w.1, h, p)) := by
      refine hemi (mono _ _ (measurableSet_Se _ _ _ _ _) htm inj) ?_ _ _ _ (hqm.comp (hslice _ _))
        (hg.comp (hslice _ _)) ?_ ?_
      · rintro p ⟨m, hm, rfl⟩
        exact hdisk m hm
      · rintro p ⟨m, hm, rfl⟩ hp0
        rw [inj.leftInvOn_invFunOn hm,
          q_refr S hw h _ (hdisk m hm) hp0 m (by rw [← he]; exact hm) rfl]
      · intro p hd hp0 hni
        by_contra hne
        have hq0 : q S w (!w.1, h, p) ≠ 0 := fun h0 => hne (by rw [h0, ENNReal.ofReal_zero])
        obtain ⟨m, hm, hr⟩ := q_refr_off S hw h p hd hp0 hq0
        rw [← hvx, ← hvy, ← hvz, ← hη, ← he] at hm
        exact hni ⟨m, hm, hr⟩
    rw [A, refract_direction (Fr_le S w.1) he2 (eta_pos S w.1) (eta_ne S w.1) S.ha hWz hu
      (fun p => g (!w.1, h, p))]
    refine setLIntegral_congr_fun (measurableSet_Se _ _ _ _ _) fun m hm => ?_
    have : refrOf S w m = (!w.1, h, refractMap η vx vy vz m) := by
      have hb : decide (tZ η vx vy vz m.1 m.2 < 0) = h := by
        have hez := hm.2.2.2
        cases h
        · rw [he] at hez
          simp only [Bool.false_eq_true, if_false, one_mul] at hez
          exact decide_eq_false (not_lt.2 hez.le)
        · rw [he] at hez
          simp only [if_true, neg_mul, one_mul, Left.neg_pos_iff] at hez
          exact decide_eq_true hez
      unfold refrOf; rw [← hvx, ← hvy, ← hvz, ← hη, hb]
    rw [this]; rfl
  -- put the four together
  have hSvm : MeasurableSet (Sv vx vy vz) := by
    refine measurableSet_setOf.2 (Measurable.and
      (measurableSet_setOf.1 (measurableSet_lt measurable_const ?_))
      (measurableSet_setOf.1 (measurableSet_lt measurable_const ?_)))
    · fun_prop
    · unfold Nz; fun_prop
  have split : ∫⁻ m in Sv vx vy vz, V m * (ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) *
        g (refrOf S w m)) =
      (∫⁻ m in Se (-1) η vx vy vz, V m * (ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) *
        g (refrOf S w m))) +
      ∫⁻ m in Se 1 η vx vy vz, V m * (ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) *
        g (refrOf S w m)) := by
    have hsub : Se (-1) η vx vy vz ∪ Se 1 η vx vy vz ⊆ Sv vx vy vz := by
      rintro m (h | h) <;> exact ⟨h.1, h.2.1⟩
    have hdisj : Disjoint (Se (-1) η vx vy vz) (Se 1 η vx vy vz) := by
      rw [disjoint_left]
      intro m h1 h2
      have a := h1.2.2.2
      have b := h2.2.2.2
      linarith
    rw [← lintegral_union (measurableSet_Se _ _ _ _ _) hdisj,
      ← lintegral_indicator hSvm,
      ← lintegral_indicator ((measurableSet_Se _ _ _ _ _).union (measurableSet_Se _ _ _ _ _))]
    refine lintegral_congr_ae ?_
    have hn0 := horizon_null (a := vx) (b := vy) (c := vz) (eta_pos S w.1) (eta_ne S w.1)
    rw [← hη] at hn0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn0] with m hm
    by_cases hU : m ∈ Se (-1) η vx vy vz ∪ Se 1 η vx vy vz
    · rw [indicator_of_mem hU, indicator_of_mem (hsub hU)]
    rw [indicator_of_notMem hU]
    by_cases hS : m ∈ Sv vx vy vz
    swap
    · rw [indicator_of_notMem hS]
    rw [indicator_of_mem hS]
    have ht : 0 < tdot vx vy vz m.1 m.2 := hS.2
    by_cases hk : 0 < kk η vx vy vz m.1 m.2
    · have hz : tZ η vx vy vz m.1 m.2 ≠ 0 := fun h0 => hm ⟨hS.1, hk, h0⟩
      exfalso
      rcases lt_or_gt_of_ne hz with h | h
      · exact hU (Or.inl ⟨hS.1, ht, hk, by linarith⟩)
      · exact hU (Or.inr ⟨hS.1, ht, hk, by linarith⟩)
    · have h1 : Fr S w.1 (cosv w m) = 1 := by
        have : 1 - η ^ 2 * (1 - cosv w m ^ 2) ≤ 0 := not_lt.1 hk
        exact S.R_tir w.1 _ (by rw [show S.n w.1 / S.n (!w.1) = η from hη.symm]; exact this)
      rw [h1, sub_self, ENNReal.ofReal_zero, zero_mul, mul_zero]
  have lhs : ∫⁻ m in Sv vx vy vz, V m * (ENNReal.ofReal (Fr S w.1 (cosv w m)) * g (reflOf w m) +
        ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) * g (refrOf S w m)) =
      (∫⁻ m in Sv vx vy vz, V m * (ENNReal.ofReal (Fr S w.1 (cosv w m)) * g (reflOf w m))) +
      ∫⁻ m in Sv vx vy vz, V m * (ENNReal.ofReal (1 - Fr S w.1 (cosv w m)) * g (refrOf S w m)) := by
    simp only [mul_add]
    exact lintegral_add_left (hVm.mul (hF.mul hgr)) _
  rw [lintegral_mu _ (hqm.fun_mul hg) w.1, up, down, refr true (-1) rfl, refr false 1 rfl,
    ← reflect_total, ← split, ← lhs]

/-! ### The whole walk -/

/-- SPEC: MaterialX.PBRSpec.md L375-389. **`lb_walk`.** Height, visible normal, Fresnel coin, and
again from the new direction; a refraction continues at `1 - u`. -/
noncomputable def walk (g : D3 → ℝ≥0∞) : ℕ → D3 → ℝ → ℝ≥0∞
  | 0, w, u => ENNReal.ofReal (attn (dir S w) (log u) 0) * g w
  | m + 1, w, u =>
    ∫⁻ x, (∫⁻ n in Sv (-w.2.2.1) (-w.2.2.2) (-wz w),
      ENNReal.ofReal (vndfXY S.a (-w.2.2.1) (-w.2.2.2) (-wz w) n) *
        (ENNReal.ofReal (Fr S w.1 (cosv w n)) * walk g m (reflOf w n) x +
          ENNReal.ofReal (1 - Fr S w.1 (cosv w n)) * walk g m (refrOf S w n) (1 - x)))
      ∂coll (data S) w u

/-- Directions on the pole or horizon are not reached. -/
theorem good_ae : ∀ᵐ w ∂μ, Good w.2.2 := by
  have h : ∀ᵐ p ∂dm, Good p := by
    unfold dm
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    have h0 : ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const
      (by fun_prop : Measurable fun p : ℝ × ℝ => 1 - p.1 * p.1 - p.2 * p.2)),
      ae_restrict_of_ae h0] with p hp hp0
    exact good_of hp hp0
  unfold μ
  have m : MeasurableSet {w : D3 | Good w.2.2} := measurable_snd.snd measurableSet_Good
  rw [Measure.ae_prod_iff_ae_ae m]
  refine Filter.Eventually.of_forall fun s => ?_
  have m' : MeasurableSet {r : Bool × (ℝ × ℝ) | Good r.2} := measurable_snd measurableSet_Good
  rw [Measure.ae_prod_iff_ae_ae m']
  exact Filter.Eventually.of_forall fun _ => h

/-- The walk is the process of `walk_samples`. -/
theorem walk_eq_exits (g : D3 → ℝ≥0∞) (hg : Measurable g) (m : ℕ) :
    ∀ (w : D3) (u : ℝ), Good w.2.2 → 0 < u → u ≤ 1 → walk S g m w u = exits (data S) μ g m w u := by
  induction m with
  | zero => intro w u _ _ _; rfl
  | succ m ih =>
    intro w u hw hu hu1
    simp only [walk, exits]
    refine lintegral_congr_ae ?_
    filter_upwards [coll_mem (data S) w hu hu1] with x hx
    set f : D3 → ℝ≥0∞ := fun w' => exits (data S) μ g m w' (next (data S) w w' x) with hf
    have hx' : 0 < 1 - x ∧ 1 - x ≤ 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have m1 := exits_measurable (data S) μ hg m hx.1 hx.2.le
    have m2 := exits_measurable (data S) μ hg m hx'.1 hx'.2
    have hfm : Measurable f := by
      have e : f = fun w' => if w'.1 = w.1 then exits (data S) μ g m w' x
          else exits (data S) μ g m w' (1 - x) := by
        funext w'
        have : (data S).side w = (data S).side w' ↔ w'.1 = w.1 := eq_comm
        simp only [hf, next, this]
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite (measurable_fst (measurableSet_singleton w.1)) m1 m2
    have hstep := step_law S hw f hfm
    have hbad := step_law S hw ({w' : D3 | Good w'.2.2}ᶜ.indicator 1)
      (measurable_one.indicator (measurable_snd.snd measurableSet_Good).compl)
    have h0 : ∫⁻ w', ENNReal.ofReal (q S w w') *
        ({w' : D3 | Good w'.2.2}ᶜ.indicator (1 : D3 → ℝ≥0∞)) w' ∂μ = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [good_ae] with w' hw'
      simp [hw']
    rw [h0] at hbad
    change _ = ∫⁻ w', ENNReal.ofReal (q S w w') * f w' ∂μ
    rw [← hstep]
    have hcos : Measurable (cosv w) := by unfold cosv tdot Nz; fun_prop
    have hVm : Measurable fun n => ENNReal.ofReal
        (vndfXY S.a (-w.2.2.1) (-w.2.2.2) (-wz w) n) := by
      unfold vndfXY Nz; fun_prop
    have hmeas : Measurable fun n => ENNReal.ofReal (vndfXY S.a (-w.2.2.1) (-w.2.2.2) (-wz w) n) *
        (ENNReal.ofReal (Fr S w.1 (cosv w n)) *
            ({w' : D3 | Good w'.2.2}ᶜ.indicator (1 : D3 → ℝ≥0∞)) (reflOf w n) +
          ENNReal.ofReal (1 - Fr S w.1 (cosv w n)) *
            ({w' : D3 | Good w'.2.2}ᶜ.indicator (1 : D3 → ℝ≥0∞)) (refrOf S w n)) := by
      have hb : Measurable ({w' : D3 | Good w'.2.2}ᶜ.indicator (1 : D3 → ℝ≥0∞)) :=
        measurable_one.indicator (measurable_snd.snd measurableSet_Good).compl
      exact hVm.mul (((measurable_Fr S w.1 hcos).ennreal_ofReal.mul
          (hb.comp (measurable_reflOf w))).add
        ((measurable_const.sub (measurable_Fr S w.1 hcos)).ennreal_ofReal.mul
          (hb.comp (measurable_refrOf S w))))
    rw [lintegral_eq_zero_iff hmeas] at hbad
    refine lintegral_congr_ae ?_
    filter_upwards [hbad] with n hn
    simp only [Pi.zero_apply, mul_eq_zero, add_eq_zero] at hn
    rcases hn with hV | ⟨hr, ht⟩
    · rw [hV, zero_mul, zero_mul]
    congr 1
    have hr1 : (reflOf w n).1 = w.1 := rfl
    have ht1 : (refrOf S w n).1 ≠ w.1 := by
      show (!w.1) ≠ w.1
      cases w.1 <;> simp
    congr 1
    · rcases hr with h | h
      · rw [h, zero_mul, zero_mul]
      · have hG : Good (reflOf w n).2.2 := by
          by_contra hc
          rw [indicator_of_mem (show reflOf w n ∈ {w' : D3 | Good w'.2.2}ᶜ from hc)] at h
          exact one_ne_zero h
        have e : next (data S) w (reflOf w n) x = x := if_pos hr1.symm
        rw [ih _ _ hG hx.1 hx.2.le]; simp only [hf, e]
    · rcases ht with h | h
      · rw [h, zero_mul, zero_mul]
      · have hG : Good (refrOf S w n).2.2 := by
          by_contra hc
          rw [indicator_of_mem (show refrOf S w n ∈ {w' : D3 | Good w'.2.2}ᶜ from hc)] at h
          exact one_ne_zero h
        have e : next (data S) w (refrOf S w n) x = 1 - x := if_neg (Ne.symm ht1)
        rw [ih _ _ hG hx'.1 hx'.2]; simp only [hf, e]

/-- The BSDF of `m + 1` collisions. -/
noncomputable def f (m : ℕ) (a b : D3) : ℝ≥0∞ :=
  bsdf μ (dir S) Prod.fst (K S) (fun w => S.n w.1) zed m a b

/-- SPEC: MaterialX.PBRSpec.md L375-389. **`lb_walk` samples the BSDF.** -/
theorem walk_samples_bsdf {a : D3} (ha : Good a.2.2) (g : D3 → ℝ≥0∞) (hg : Measurable g) (m : ℕ) :
    walk S g (m + 1) a 1 = ∫⁻ b, ENNReal.ofReal (zed b) * f S m a b * g b ∂μ := by
  rw [walk_eq_exits S g hg (m + 1) a 1 ha one_pos le_rfl]
  exact walk_samples (data S) μ (K S) (fun w => S.n w.1) zed (K_nonneg S) zed_pos
    (q_eq S) hg m a

/-- SPEC: MaterialX.PBRSpec.md L375-389. **That BSDF is reciprocal**: `n_b² f(-b, -a) = n_a² f(a, b)`,
summed over every number of bounces. -/
theorem walk_reciprocal (a b : D3) :
    ENNReal.ofReal (S.n b.1 ^ 2) * ∑' m, f S m (neg b) (neg a) =
      ENNReal.ofReal (S.n a.1 ^ 2) * ∑' m, f S m a b :=
  total_reciprocal μ (dir S) Prod.fst negE (K S) (fun w => S.n w.1) zed neg_preserving
    (dir_neg S) (fun _ => rfl) (fun x y => K_neg S x y) (fun _ => rfl) zed_neg a b

/-- SPEC: MaterialX.PBRSpec.md L375-389. The statements are not empty: glass in air. -/
noncomputable example : Surf := Surf.fresnel (1 / 2) (fun s => if s then 1 else 3 / 2) (by norm_num)
  (fun s => by split_ifs <;> norm_num) (by norm_num)

end MtlxSpec.LightBsdf.WalkDielectric
