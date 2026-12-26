import Mathlib.MeasureTheory.Measure.Prod
import MtlxSpec.Extension.LightBsdfWalkHeightDensity
import MtlxSpec.Extension.LightBsdfWalkSumRefract

/-! EXT-SUPPORT: EXT-003 — the walk samples the BSDF that is reciprocal.

`exits` is the walk as a random process, one collision at a time: the height is drawn by
`upCollision` or `downCollision` (`lb_walk`'s own draws), the next direction has a density `q`, and a
refraction continues at `1 - u`. `walk_samples`: the directions that leave after `m + 1` collisions
have the density `z(b) · f_m(a, b)`, with `f_m` the `bsdf` of `LightBsdfWalkSumRefract`, for any
starting direction `a` and every exit test function `g`.

The density `q` is assumed to satisfy `rate(w) q(w, w') = K(w, w') n(w')² / z(w)`. That is the form
of `reflect_up` and `refract_direction` (`LightBsdfWalkDirection`), which give it in the disk
coordinates of one side; `LightBsdfWalkDielectric` carries those into one direction space with its
measure and discharges the assumption. -/

namespace MtlxSpec.LightBsdf.WalkLaw
open MeasureTheory Set Real Walk WalkReverse WalkSumRefract WalkHeightDensity
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- What the walk needs of its directions. -/
structure Data (α : Type*) [MeasurableSpace α] where
  dir : α → Dir
  side : α → Bool
  q : α → α → ℝ
  lam_pos : ∀ w, 0 < (dir w).lam
  lam_meas : Measurable fun w => (dir w).lam
  up_meas : Measurable fun w => (dir w).up
  side_meas : Measurable side
  q_meas : Measurable (Function.uncurry q)
  q_nonneg : ∀ w w', 0 ≤ q w w'

/-- SPEC: MaterialX.PBRSpec.md L375-389. The height in the frame of the side the walk goes on to. -/
noncomputable def next (D : Data α) (w w' : α) (x : ℝ) : ℝ :=
  if D.side w = D.side w' then x else 1 - x

/-- SPEC: MaterialX.PBRSpec.md L375-389. The height draw of a ray going along `w` from `u`. -/
noncomputable def coll (D : Data α) (w : α) (u : ℝ) : Measure ℝ :=
  if (D.dir w).up then upCollision (D.dir w).lam u else downCollision ((D.dir w).lam + 1) u

/-- SPEC: MaterialX.PBRSpec.md L375-389. **The walk.** The expectation of `g` over the direction it
leaves along after exactly `m` collisions, from direction `w` at height `u`. -/
noncomputable def exits (D : Data α) (μ : Measure α) (g : α → ℝ≥0∞) : ℕ → α → ℝ → ℝ≥0∞
  | 0, w, u => ENNReal.ofReal (attn (D.dir w) (log u) 0) * g w
  | m + 1, w, u =>
    ∫⁻ x, (∫⁻ w', ENNReal.ofReal (D.q w w') * exits D μ g m w' (next D w w' x) ∂μ) ∂coll D w u

/-- The factor of one collision in `du`: `rate · q · attn / u`. -/
private noncomputable def step (D : Data α) (w w' : α) (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (rate (D.dir w) * D.q w w') * ENNReal.ofReal (attn (D.dir w) a (log x) * x⁻¹)

/-- The integrand of a path, heights measured in `du`. -/
private noncomputable def W (D : Data α) (g : α → ℝ≥0∞) : ℝ → List α → List ℝ → ℝ≥0∞
  | a, w :: w' :: ws, x :: us => step D w w' a x * W D g (log (next D w w' x)) (w' :: ws) us
  | a, [w], [] => ENNReal.ofReal (attn (D.dir w) a 0) * g w
  | _, _, _ => 0

private theorem meas_attn {β : Type*} [MeasurableSpace β] (D : Data α) {w : β → α} {a b : β → ℝ}
    (hw : Measurable w) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun p => attn (D.dir (w p)) (a p) (b p) := by
  have hu : MeasurableSet {p | (D.dir (w p)).up = true} :=
    (D.up_meas.comp hw) (measurableSet_singleton true)
  have hl := D.lam_meas.comp hw
  have e : (fun p => attn (D.dir (w p)) (a p) (b p)) = fun p =>
      if (D.dir (w p)).up = true then
        (if a p ≤ b p then exp (-(D.dir (w p)).lam * |b p - a p|) else 0)
      else (if b p ≤ a p then exp (-((D.dir (w p)).lam + 1) * |b p - a p|) else 0) := by
    funext p
    unfold attn rate
    cases (D.dir (w p)).up <;> simp
  rw [e]
  refine Measurable.ite hu (Measurable.ite (measurableSet_le ha hb) ?_ measurable_const)
    (Measurable.ite (measurableSet_le hb ha) ?_ measurable_const)
  · exact (hl.neg.mul (continuous_abs.measurable.comp (hb.sub ha))).exp
  · exact ((hl.add_const 1).neg.mul (continuous_abs.measurable.comp (hb.sub ha))).exp

private theorem meas_rate {β : Type*} [MeasurableSpace β] (D : Data α) {w : β → α}
    (hw : Measurable w) : Measurable fun p => rate (D.dir (w p)) := by
  have hu : MeasurableSet {p | (D.dir (w p)).up = true} :=
    (D.up_meas.comp hw) (measurableSet_singleton true)
  have hl := D.lam_meas.comp hw
  unfold rate
  exact Measurable.ite hu hl (hl.add_const 1)

private theorem meas_step {β : Type*} [MeasurableSpace β] (D : Data α) {w w' : β → α} {a x : β → ℝ}
    (hw : Measurable w) (hw' : Measurable w') (ha : Measurable a) (hx : Measurable x) :
    Measurable fun p => step D (w p) (w' p) (a p) (x p) := by
  unfold step
  exact ((meas_rate D hw).mul (D.q_meas.comp (hw.prodMk hw'))).ennreal_ofReal.mul
    ((meas_attn D hw ha hx.log).mul hx.inv).ennreal_ofReal

private theorem meas_next {β : Type*} [MeasurableSpace β] (D : Data α) {w w' : β → α} {x : β → ℝ}
    (hw : Measurable w) (hw' : Measurable w') (hx : Measurable x) :
    Measurable fun p => next D (w p) (w' p) (x p) := by
  unfold next
  exact Measurable.ite (measurableSet_eq_fun (D.side_meas.comp hw) (D.side_meas.comp hw'))
    hx (measurable_const.sub hx)

private theorem meas_W (D : Data α) {g : α → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    ∀ {β : Type _} [MeasurableSpace β] {a : β → ℝ} {w : β → α} {ys : β → Fin n → α}
      {us : β → Fin n → ℝ}, Measurable a → Measurable w → Measurable ys → Measurable us →
      Measurable fun p => W D g (a p) (w p :: List.ofFn (ys p)) (List.ofFn (us p)) := by
  induction n with
  | zero =>
    intro β _ a w ys us ha hw _ _
    simp only [List.ofFn_zero, W]
    exact (meas_attn D hw ha measurable_const).ennreal_ofReal.mul (hg.comp hw)
  | succ n ih =>
    intro β _ a w ys us ha hw hys hus
    simp only [List.ofFn_succ, W]
    have y0 : Measurable fun p => ys p 0 := (measurable_pi_apply 0).comp hys
    have u0 : Measurable fun p => us p 0 := (measurable_pi_apply 0).comp hus
    exact (meas_step D hw y0 ha u0).mul (ih (meas_next D hw y0 u0).log y0
      (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hys)
      (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hus))

/-- Heights in `du` on `(0, 1)`. -/
noncomputable def base : Measure ℝ := volume.restrict (Ioo 0 1)

instance : SigmaFinite base := by unfold base; infer_instance

/-- The path integral from `w` at log-height `a` with `n` collisions. -/
private noncomputable def flat (D : Data α) (μ : Measure α) (g : α → ℝ≥0∞) (n : ℕ) (a : ℝ)
    (w : α) : ℝ≥0∞ :=
  ∫⁻ ys : Fin n → α, (∫⁻ us : Fin n → ℝ, W D g a (w :: List.ofFn ys) (List.ofFn us)
    ∂Measure.pi fun _ => base) ∂Measure.pi fun _ => μ

private theorem lintegral_pi_succ {β : Type*} [MeasurableSpace β] {n : ℕ} (ν : Fin (n + 1) → Measure β)
    [∀ i, SigmaFinite (ν i)] (f : (Fin (n + 1) → β) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi ν =
      ∫⁻ h, (∫⁻ t, f (Fin.cons h t) ∂Measure.pi fun i => ν i.succ) ∂ν 0 := by
  have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f,
    lintegral_prod _ (by exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable)]
  simp only [Fin.zero_succAbove]
  refine lintegral_congr fun h => lintegral_congr fun t => ?_
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem flat_succ (D : Data α) (μ : Measure α) [SigmaFinite μ] {g : α → ℝ≥0∞}
    (hg : Measurable g) (n : ℕ) (a : ℝ) (w : α) :
    flat D μ g (n + 1) a w =
      ∫⁻ x, (∫⁻ y, step D w y a x * flat D μ g n (log (next D w y x)) y ∂μ) ∂base := by
  -- the integrand as a function of the first direction, the other directions and the first height
  have inner : Measurable fun p : (α × (Fin n → α)) × ℝ =>
      ∫⁻ us : Fin n → ℝ, W D g (log (next D w p.1.1 p.2)) (p.1.1 :: List.ofFn p.1.2) (List.ofFn us)
        ∂Measure.pi fun _ => base := by
    have hx : Measurable fun q : ((α × (Fin n → α)) × ℝ) × (Fin n → ℝ) => q.1.2 :=
      measurable_fst.snd
    have hy : Measurable fun q : ((α × (Fin n → α)) × ℝ) × (Fin n → ℝ) => q.1.1.1 :=
      measurable_fst.fst.fst
    refine Measurable.lintegral_prod_right' (f := fun q : ((α × (Fin n → α)) × ℝ) × (Fin n → ℝ) =>
      W D g (log (next D w q.1.1.1 q.1.2)) (q.1.1.1 :: List.ofFn q.1.1.2) (List.ofFn q.2)) ?_
    exact meas_W D hg n (meas_next D measurable_const hy hx).log hy measurable_fst.fst.snd
      measurable_snd
  have full : Measurable fun p : (α × (Fin n → α)) × ℝ => step D w p.1.1 a p.2 *
      ∫⁻ us : Fin n → ℝ, W D g (log (next D w p.1.1 p.2)) (p.1.1 :: List.ofFn p.1.2) (List.ofFn us)
        ∂Measure.pi fun _ => base :=
    (meas_step D measurable_const measurable_fst.fst measurable_const measurable_snd).mul inner
  have e1 : ∀ ys : Fin (n + 1) → α,
      (∫⁻ us : Fin (n + 1) → ℝ, W D g a (w :: List.ofFn ys) (List.ofFn us)
        ∂Measure.pi fun _ => base) =
      ∫⁻ x, step D w (ys 0) a x * (∫⁻ us : Fin n → ℝ, W D g (log (next D w (ys 0) x))
        (ys 0 :: List.ofFn (Fin.tail ys)) (List.ofFn us) ∂Measure.pi fun _ => base) ∂base := by
    intro ys
    rw [lintegral_pi_succ _ _ (meas_W D hg (n + 1) measurable_const measurable_const
      measurable_const measurable_id')]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul]
    · refine lintegral_congr fun us => ?_
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, W]
      rfl
    · exact meas_W D hg n measurable_const measurable_const measurable_const measurable_id'
  conv_lhs => unfold flat
  rw [lintegral_congr e1]
  have hsplit : Measurable fun ys : Fin (n + 1) → α => ∫⁻ x, step D w (ys 0) a x *
      (∫⁻ us : Fin n → ℝ, W D g (log (next D w (ys 0) x)) (ys 0 :: List.ofFn (Fin.tail ys))
        (List.ofFn us) ∂Measure.pi fun _ => base) ∂base := by
    refine Measurable.lintegral_prod_right' (f := fun q : (Fin (n + 1) → α) × ℝ =>
      step D w (q.1 0) a q.2 * ∫⁻ us : Fin n → ℝ, W D g (log (next D w (q.1 0) q.2))
        (q.1 0 :: List.ofFn (Fin.tail q.1)) (List.ofFn us) ∂Measure.pi fun _ => base) ?_
    have m : Measurable fun q : (Fin (n + 1) → α) × ℝ => ((q.1 0, Fin.tail q.1), q.2) :=
      (((measurable_pi_apply 0).comp measurable_fst).prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.succ).comp measurable_fst)).prodMk measurable_snd
    exact full.comp m
  rw [lintegral_pi_succ _ _ hsplit]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hy : ∀ y : α, (∫⁻ ys : Fin n → α, (∫⁻ x, step D w y a x * (∫⁻ us : Fin n → ℝ,
        W D g (log (next D w y x)) (y :: List.ofFn ys) (List.ofFn us) ∂Measure.pi fun _ => base)
        ∂base) ∂Measure.pi fun _ => μ) =
      ∫⁻ x, step D w y a x * flat D μ g n (log (next D w y x)) y ∂base := by
    intro y
    have m : Measurable fun q : (Fin n → α) × ℝ => ((y, q.1), q.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    rw [lintegral_lintegral_swap (by exact (full.comp m).aemeasurable)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul]
    · rfl
    · have m' : Measurable fun ys : Fin n → α => ((y, ys), x) :=
        (measurable_const.prodMk measurable_id).prodMk measurable_const
      exact inner.comp m'
  rw [lintegral_congr hy, lintegral_lintegral_swap]
  have hflat : Measurable fun q : α × ℝ => flat D μ g n (log (next D w q.1 q.2)) q.1 := by
    have m : Measurable fun r : (α × ℝ) × (Fin n → α) => ((r.1.1, r.2), r.1.2) :=
      (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
    exact Measurable.lintegral_prod_right' (f := fun r : (α × ℝ) × (Fin n → α) =>
      ∫⁻ us : Fin n → ℝ, W D g (log (next D w r.1.1 r.1.2)) (r.1.1 :: List.ofFn r.2) (List.ofFn us)
        ∂Measure.pi fun _ => base) (inner.comp m)
  exact ((meas_step D measurable_const measurable_fst measurable_const measurable_snd).mul
    hflat).aemeasurable

/-- The height draw is `rate · attn / x dx` on `(0, 1)`. -/
theorem lintegral_coll (D : Data α) (w : α) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂coll D w u =
      ∫⁻ x, ENNReal.ofReal (rate (D.dir w) * (attn (D.dir w) (log u) (log x) * x⁻¹)) * f x ∂base := by
  have hl := D.lam_pos w
  have key : ∀ (d : Dir), d = D.dir w → ∀ x ∈ Ioo (0 : ℝ) 1,
      rate d * (attn d (log u) (log x) * x⁻¹) =
        if d.up then (if u ≤ x then d.lam * (u / x) ^ d.lam / x else 0)
        else (if x ≤ u then (d.lam + 1) * (x / u) ^ (d.lam + 1) / x else 0) := by
    intro d hd x hx
    have hlam : 0 < d.lam := hd ▸ hl
    obtain ⟨lam, up⟩ := d
    cases up
    · simp only [Bool.false_eq_true, ite_false]
      split_ifs with h
      · rw [down_density_eq (lam := lam) hx.1 h]; ring
      · have : ¬ log x ≤ log u := fun c => h ((log_le_log_iff hx.1 hu).1 c)
        simp [attn, this]
    · simp only [ite_true]
      split_ifs with h
      · rw [(upExit_eq (lam := lam) (x := x) hlam hu hu1).2 hx.1 h]; ring
      · have : ¬ log u ≤ log x := fun c => h ((log_le_log_iff hu hx.1).1 c)
        simp [attn, this]
  have hb : ∀ᵐ x ∂base, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  unfold coll
  by_cases hup : (D.dir w).up = true
  · rw [if_pos hup, upCollision_eq hl hu hu1 f hf]
    have e : (∫⁻ x, ENNReal.ofReal (rate (D.dir w) * (attn (D.dir w) (log u) (log x) * x⁻¹)) * f x
        ∂base) = ∫⁻ x in Ioo (0 : ℝ) 1, (Ici u).indicator
          (fun x => ENNReal.ofReal ((D.dir w).lam * (u / x) ^ (D.dir w).lam / x) * f x) x := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [key _ rfl x hx, if_pos hup]
      by_cases h : u ≤ x <;> simp [h]
    rw [e, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have : Ici u ∩ Ioo 0 1 = Ico u 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_lt_of_le hu h.1, h.2⟩⟩
    rw [this]
  · rw [if_neg hup, downCollision_eq (by linarith : 0 < (D.dir w).lam + 1) hu f hf]
    have e : (∫⁻ x, ENNReal.ofReal (rate (D.dir w) * (attn (D.dir w) (log u) (log x) * x⁻¹)) * f x
        ∂base) = ∫⁻ x in Ioo (0 : ℝ) 1, (Iic u).indicator (fun x =>
          ENNReal.ofReal (((D.dir w).lam + 1) * (x / u) ^ ((D.dir w).lam + 1) / x) * f x) x := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [key _ rfl x hx, if_neg hup]
      by_cases h : x ≤ u <;> simp [h]
    rw [e, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    refine setLIntegral_congr ?_
    have h1 : (Ioc 0 u : Set ℝ) =ᵐ[volume] (Ioo 0 u : Set ℝ) := Ioo_ae_eq_Ioc.symm
    have h2 : (Iic u ∩ Ioo 0 1 : Set ℝ) =ᵐ[volume] (Ioo 0 u : Set ℝ) := by
      have : (Iio u ∩ Ioo 0 1 : Set ℝ) = Ioo 0 u := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_lt_of_le h.2 hu1⟩⟩
      rw [← this]
      exact (Iio_ae_eq_Iic.symm).inter (Filter.EventuallyEq.refl _ _)
    exact h1.trans h2.symm

/-- The walk is the path integral. -/
private theorem exits_eq_flat (D : Data α) (μ : Measure α) [SigmaFinite μ] {g : α → ℝ≥0∞}
    (hg : Measurable g) (n : ℕ) :
    ∀ (w : α) (u : ℝ), 0 < u → u ≤ 1 → exits D μ g n w u = flat D μ g n (log u) w := by
  induction n with
  | zero =>
    intro w u _ _
    simp [exits, flat, W, lintegral_unique, Measure.pi_univ]
  | succ n ih =>
    intro w u hu hu1
    have hflat : Measurable fun q : α × ℝ => flat D μ g n (log (next D w q.1 q.2)) q.1 := by
      have m : Measurable fun r : ((α × ℝ) × (Fin n → α)) × (Fin n → ℝ) =>
          W D g (log (next D w r.1.1.1 r.1.1.2)) (r.1.1.1 :: List.ofFn r.1.2) (List.ofFn r.2) :=
        meas_W D hg n (meas_next D measurable_const measurable_fst.fst.fst
          measurable_fst.fst.snd).log measurable_fst.fst.fst measurable_fst.snd measurable_snd
      exact Measurable.lintegral_prod_right' (f := fun r : (α × ℝ) × (Fin n → α) =>
        ∫⁻ us : Fin n → ℝ, W D g (log (next D w r.1.1 r.1.2)) (r.1.1 :: List.ofFn r.2) (List.ofFn us)
          ∂Measure.pi fun _ => base) (Measurable.lintegral_prod_right' m)
    have hq : Measurable fun q : ℝ × α => ENNReal.ofReal (D.q w q.2) :=
      (D.q_meas.comp (measurable_const.prodMk measurable_snd)).ennreal_ofReal
    have hin : Measurable fun x => ∫⁻ y, ENNReal.ofReal (D.q w y) *
        flat D μ g n (log (next D w y x)) y ∂μ := by
      refine Measurable.lintegral_prod_right' (f := fun q : ℝ × α => ENNReal.ofReal (D.q w q.2) *
        flat D μ g n (log (next D w q.2 q.1)) q.2) ?_
      exact hq.mul (hflat.comp (measurable_snd.prodMk measurable_fst))
    have hb : ∀ᵐ x ∂base, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have e : exits D μ g (n + 1) w u =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (D.q w y) * flat D μ g n (log (next D w y x)) y ∂μ)
          ∂coll D w u := by
      have hc : ∀ᵐ x ∂coll D w u, x ∈ Ioo (0 : ℝ) 1 := by
        have h0 := lintegral_coll D w hu hu1 ((Ioo (0 : ℝ) 1)ᶜ.indicator 1)
          (measurable_one.indicator measurableSet_Ioo.compl)
        rw [lintegral_indicator_one measurableSet_Ioo.compl] at h0
        rw [ae_iff]
        refine h0.trans (lintegral_eq_zero_of_ae_eq_zero ?_)
        filter_upwards [hb] with x hx
        simp [hx]
      simp only [exits]
      refine lintegral_congr_ae ?_
      filter_upwards [hc] with x hx
      refine lintegral_congr fun y => ?_
      have h1 : 0 < next D w y x ∧ next D w y x ≤ 1 := by
        unfold next
        split_ifs
        · exact ⟨hx.1, hx.2.le⟩
        · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [ih y _ h1.1 h1.2]
    rw [e, flat_succ D μ hg, lintegral_coll D w hu hu1 _ hin]
    refine lintegral_congr fun x => ?_
    have hm : Measurable fun y => ENNReal.ofReal (D.q w y) * flat D μ g n (log (next D w y x)) y := by
      refine Measurable.mul ?_ ?_
      · exact (D.q_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      · exact hflat.comp (f := fun y => (y, x)) (measurable_id.prodMk measurable_const)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun y => ?_
    have hr : 0 ≤ rate (D.dir w) := by
      unfold rate
      split_ifs <;> linarith [D.lam_pos w]
    unfold step
    rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul hr]
    ring

/-- The directions of a walk after `m` collisions, as a function of the starting direction. -/
theorem exits_measurable (D : Data α) (μ : Measure α) [SigmaFinite μ] {g : α → ℝ≥0∞}
    (hg : Measurable g) (m : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    Measurable fun w => exits D μ g m w u := by
  have e : (fun w => exits D μ g m w u) = fun w => flat D μ g m (log u) w :=
    funext fun w => exits_eq_flat D μ hg m w u hu hu1
  rw [e]
  have h : Measurable fun r : (α × (Fin m → α)) × (Fin m → ℝ) =>
      W D g (log u) (r.1.1 :: List.ofFn r.1.2) (List.ofFn r.2) :=
    meas_W D hg m measurable_const measurable_fst.fst measurable_fst.snd measurable_snd
  exact Measurable.lintegral_prod_right' (f := fun r : α × (Fin m → α) =>
    ∫⁻ us : Fin m → ℝ, W D g (log u) (r.1 :: List.ofFn r.2) (List.ofFn us)
      ∂Measure.pi fun _ => base) (Measurable.lintegral_prod_right' h)

/-- The height draws stay in `(0, 1)`. -/
theorem coll_mem (D : Data α) (w : α) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    ∀ᵐ x ∂coll D w u, x ∈ Ioo (0 : ℝ) 1 := by
  have hb : ∀ᵐ x ∂base, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have h0 := lintegral_coll D w hu hu1 ((Ioo (0 : ℝ) 1)ᶜ.indicator 1)
    (measurable_one.indicator measurableSet_Ioo.compl)
  rw [lintegral_indicator_one measurableSet_Ioo.compl] at h0
  rw [ae_iff]
  refine h0.trans (lintegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [hb] with x hx
  simp [hx]

/-- The walk is jointly measurable in its direction and height, on the heights it uses. -/
theorem exits_joint (D : Data α) (μ : Measure α) [SigmaFinite μ] {g : α → ℝ≥0∞}
    (hg : Measurable g) : ∃ F : ℕ → α → ℝ → ℝ≥0∞,
      (∀ m, Measurable fun p : α × ℝ => F m p.1 p.2) ∧
        ∀ m w u, 0 < u → u ≤ 1 → exits D μ g m w u = F m w u := by
  refine ⟨fun m w u => flat D μ g m (log u) w, fun m => ?_,
    fun m w u hu hu1 => exits_eq_flat D μ hg m w u hu hu1⟩
  have h : Measurable fun r : ((α × ℝ) × (Fin m → α)) × (Fin m → ℝ) =>
      W D g (log r.1.1.2) (r.1.1.1 :: List.ofFn r.1.2) (List.ofFn r.2) :=
    meas_W D hg m measurable_fst.fst.snd.log measurable_fst.fst.fst measurable_fst.snd measurable_snd
  exact Measurable.lintegral_prod_right' (f := fun r : (α × ℝ) × (Fin m → α) =>
    ∫⁻ us : Fin m → ℝ, W D g (log r.1.2) (r.1.1 :: List.ofFn r.2) (List.ofFn us)
      ∂Measure.pi fun _ => base) (Measurable.lintegral_prod_right' h)

/-- A product of measures with densities. -/
private theorem lintegral_pi_withDensity (n : ℕ) :
    ∀ (ρ : Fin n → ℝ → ℝ≥0∞) (_ : ∀ i, Measurable (ρ i))
      [∀ i, SigmaFinite (base.withDensity (ρ i))] (f : (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ u, f u ∂Measure.pi (fun i => base.withDensity (ρ i)) =
        ∫⁻ u, (∏ i, ρ i (u i)) * f u ∂Measure.pi fun _ => base := by
  induction n with
  | zero =>
    intro ρ _ _ f _
    simp [lintegral_unique, Measure.pi_univ]
  | succ n ih =>
    intro ρ hρ _ f hf
    have hp : Measurable fun u : Fin (n + 1) → ℝ => ∏ i, ρ i (u i) :=
      Finset.measurable_prod _ fun i _ => (hρ i).comp (measurable_pi_apply i)
    have hcons : Measurable fun q : ℝ × (Fin n → ℝ) => (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ) := by
      refine Measurable.of_eval fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using measurable_fst
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hfc : ∀ h : ℝ, Measurable fun t : Fin n → ℝ => f (Fin.cons h t) := fun h =>
      hf.comp (hcons.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_pi_succ _ _ hf, lintegral_pi_succ _ _ (hp.fun_mul hf)]
    have e : ∀ h, (∫⁻ t : Fin n → ℝ, f (Fin.cons h t) ∂Measure.pi fun i => base.withDensity (ρ i.succ)) =
        ∫⁻ t : Fin n → ℝ, (∏ i, ρ i.succ (t i)) * f (Fin.cons h t) ∂Measure.pi fun _ => base :=
      fun h => ih (fun i => ρ i.succ) (fun i => hρ i.succ) _ (hfc h)
    have hpt : Measurable fun q : ℝ × (Fin n → ℝ) =>
        (∏ i, ρ i.succ (q.2 i)) * f (Fin.cons q.1 q.2) :=
      (Finset.measurable_prod _ fun i _ => (hρ i.succ).comp
        ((measurable_pi_apply i).comp measurable_snd)).mul (hf.comp hcons)
    rw [lintegral_congr e, lintegral_withDensity_eq_lintegral_mul _ (hρ 0)
      (Measurable.lintegral_prod_right' hpt)]
    refine lintegral_congr fun h => ?_
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul]
    · refine lintegral_congr fun t => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · exact hpt.comp (measurable_const.prodMk measurable_id)

/-- The density of `nu` with respect to `du`. -/
private noncomputable def rho (same : Bool) : ℝ → ℝ≥0∞ :=
  if same then fun u => ENNReal.ofReal u⁻¹ else 1

private theorem nu_eq (same : Bool) : nu same = base.withDensity (rho same) := by
  unfold nu rho base
  split_ifs <;> simp [withDensity_one]

private theorem meas_rho (same : Bool) : Measurable (rho same) := by
  unfold rho
  split_ifs
  · exact measurable_inv.ennreal_ofReal
  · exact measurable_const

private theorem attn_nonneg (d : Dir) (a b : ℝ) : 0 ≤ attn d a b := by
  unfold attn
  split_ifs <;> positivity

private theorem heights_nonneg (D : Data α) : ∀ (ws : List α) (us : List ℝ) (a : ℝ),
    (∀ u ∈ us, 0 < u ∧ u < 1) → 0 ≤ heights D.dir D.side 0 a ws us
  | w :: w' :: ws, x :: us, a, hu => by
    obtain ⟨h0, h1⟩ := hu x (by simp)
    have ih := fun b => heights_nonneg D (w' :: ws) us b fun v hv => hu v (by simp [hv])
    simp only [heights]
    refine mul_nonneg (attn_nonneg _ _ _) ?_
    split_ifs
    · exact ih _
    · exact mul_nonneg (inv_nonneg.2 h0.le) (ih _)
  | [w], [], a, _ => by simp only [heights]; exact attn_nonneg _ _ _
  | [], _, _, _ => by simp [heights]
  | [_], _ :: _, _, _ => by simp [heights]
  | _ :: _ :: _, [], _, _ => by simp [heights]

/-- The walk's integrand on one path is the path density of the BSDF, times `z g` of the exit. -/
private theorem W_eq (D : Data α) (K : α → α → ℝ) (n z : α → ℝ) (g : α → ℝ≥0∞)
    (hK : ∀ w w', 0 ≤ K w w') (hz : ∀ w, 0 < z w)
    (hq : ∀ w w', rate (D.dir w) * D.q w w' = K w w' * n w' ^ 2 / z w) (b : α) :
    ∀ (xs : List α) (w : α) (us : List ℝ) (a : ℝ), us.length = xs.length + 1 →
      (∀ u ∈ us, 0 < u ∧ u < 1) →
      (List.zipWith (fun s u => rho s u)
          (List.zipWith (fun p r => D.side p == D.side r) (w :: (xs ++ [b])) (xs ++ [b])) us).prod *
        ENNReal.ofReal (heights D.dir D.side 0 a (w :: (xs ++ [b])) us *
          kernels K (w :: (xs ++ [b])) * ((xs ++ [b]).map fun v => n v ^ 2).prod /
          ((w :: (xs ++ [b])).map z).prod * z b) * g b =
      W D g a (w :: (xs ++ [b])) us := by
  have hknn : ∀ l : List α, 0 ≤ kernels K l := by
    intro l
    induction l with
    | nil => simp [kernels]
    | cons x l ih =>
      cases l with
      | nil => simp [kernels]
      | cons y l => exact mul_nonneg (hK _ _) ih
  have hzp : ∀ l : List α, 0 < (l.map z).prod := by
    intro l
    refine List.prod_pos fun c hc => ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
    exact hz v
  have hnp : ∀ l : List α, 0 ≤ (l.map fun v => n v ^ 2).prod := by
    intro l
    refine List.prod_nonneg fun c hc => ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
    exact sq_nonneg _
  -- one collision
  have one : ∀ (w y : α) (ys : List α) (x a : ℝ) (us : List ℝ), 0 < x → x < 1 →
      (∀ u ∈ us, 0 < u ∧ u < 1) → ∀ (h : ℝ), h = z (((y :: ys).getLast (by simp))) → ∀ P : ℝ≥0∞,
      (rho (D.side w == D.side y) x * P) *
        ENNReal.ofReal (heights D.dir D.side 0 a (w :: y :: ys) (x :: us) *
          kernels K (w :: y :: ys) * ((y :: ys).map fun v => n v ^ 2).prod /
          ((w :: y :: ys).map z).prod * h) =
      step D w y a x * (P * ENNReal.ofReal (heights D.dir D.side 0 (log (next D w y x)) (y :: ys) us *
          kernels K (y :: ys) * (ys.map fun v => n v ^ 2).prod / ((y :: ys).map z).prod * h)) := by
    intro w y ys x a us hx0 hx1 hu h _ P
    have hX := heights_nonneg D (y :: ys) us (log (next D w y x)) hu
    set X := heights D.dir D.side 0 (log (next D w y x)) (y :: ys) us with hXdef
    have hH : heights D.dir D.side 0 a (w :: y :: ys) (x :: us) =
        attn (D.dir w) a (log x) * ((if D.side w = D.side y then 1 else x⁻¹) * X) := by
      simp only [heights, hXdef, next]
      split_ifs <;> ring
    have hr : rho (D.side w == D.side y) x * ENNReal.ofReal (if D.side w = D.side y then 1 else x⁻¹) =
        ENNReal.ofReal x⁻¹ := by
      unfold rho
      by_cases hs : D.side w = D.side y <;> simp [hs]
    have hrate : 0 ≤ rate (D.dir w) * D.q w y := by
      rw [hq]; exact div_nonneg (mul_nonneg (hK _ _) (sq_nonneg _)) (hz _).le
    have e : heights D.dir D.side 0 a (w :: y :: ys) (x :: us) * kernels K (w :: y :: ys) *
        ((y :: ys).map fun v => n v ^ 2).prod / ((w :: y :: ys).map z).prod * h =
        (if D.side w = D.side y then 1 else x⁻¹) * (attn (D.dir w) a (log x) *
          (rate (D.dir w) * D.q w y) * (X * kernels K (y :: ys) *
          (ys.map fun v => n v ^ 2).prod / ((y :: ys).map z).prod * h)) := by
      rw [hH, hq]
      simp only [kernels, List.map_cons, List.prod_cons]
      have := (hz w).ne'
      have := (hz y).ne'
      have := (hzp ys).ne'
      field_simp
    have hif : 0 ≤ (if D.side w = D.side y then (1 : ℝ) else x⁻¹) := by
      split_ifs
      · exact zero_le_one
      · exact inv_nonneg.2 hx0.le
    unfold step
    rw [e, ENNReal.ofReal_mul hif, ENNReal.ofReal_mul (mul_nonneg (attn_nonneg _ _ _) hrate),
      ENNReal.ofReal_mul (attn_nonneg _ _ _), ENNReal.ofReal_mul (attn_nonneg _ _ _), ← hr]
    ring
  intro xs
  induction xs with
  | nil =>
    intro w us a hl hu
    match us, hl with
    | [x], _ =>
      obtain ⟨h0, h1⟩ := hu x (by simp)
      have h := one w b [] x a [] h0 h1 (by simp) (z b) rfl 1
      simp only [List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_right, List.prod_cons,
        List.prod_nil]
      rw [h, one_mul]
      simp only [W, heights, kernels, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]
      rw [div_mul_cancel₀ _ (hz b).ne']
      exact mul_assoc _ _ _
  | cons y xs ih =>
    intro w us a hl hu
    match us, hl with
    | x :: us, hl =>
      obtain ⟨h0, h1⟩ := hu x (by simp)
      have hu' : ∀ v ∈ us, 0 < v ∧ v < 1 := fun v hv => hu v (by simp [hv])
      have hlast : z b = z ((y :: (xs ++ [b])).getLast (by simp)) := by simp
      simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons]
      rw [one w y (xs ++ [b]) x a us h0 h1 hu' (z b) hlast, mul_assoc,
        ih y us _ (by simpa using hl) hu']
      simp only [W]

private theorem zip_ofFn (side : α → Bool) {m : ℕ} (ws : List α) (hws : ws.length = m + 2)
    (u : Fin (m + 1) → ℝ) :
    (List.zipWith (fun s x => rho s x)
        (List.zipWith (fun p r => side p == side r) ws ws.tail) (List.ofFn u)).prod =
      ∏ i : Fin (m + 1), rho (side (ws[i.val]'(by omega)) == side (ws[i.val + 1]'(by omega))) (u i) := by
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hws]
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_tail]

/-- SPEC: MaterialX.PBRSpec.md L375-389. **The walk samples the BSDF.** From direction `a` at the
top, the directions that leave after `m + 1` collisions have the density `z(b) f_m(a, b)`. -/
theorem walk_samples (D : Data α) (μ : Measure α) [SigmaFinite μ] (K : α → α → ℝ) (n z : α → ℝ)
    (hK : ∀ w w', 0 ≤ K w w') (hz : ∀ w, 0 < z w)
    (hq : ∀ w w', rate (D.dir w) * D.q w w' = K w w' * n w' ^ 2 / z w)
    {g : α → ℝ≥0∞} (hg : Measurable g) (m : ℕ) (a : α) :
    exits D μ g (m + 1) a 1 =
      ∫⁻ b, ENNReal.ofReal (z b) * bsdf μ D.dir D.side K n z m a b * g b ∂μ := by
  rw [exits_eq_flat D μ hg (m + 1) a 1 one_pos le_rfl, log_one]
  unfold flat
  -- the last direction is the exit
  have hF : Measurable fun ys : Fin (m + 1) → α => ∫⁻ us : Fin (m + 1) → ℝ,
      W D g 0 (a :: List.ofFn ys) (List.ofFn us) ∂Measure.pi fun _ => base :=
    Measurable.lintegral_prod_right' (f := fun q : (Fin (m + 1) → α) × (Fin (m + 1) → ℝ) =>
      W D g 0 (a :: List.ofFn q.1) (List.ofFn q.2))
      (meas_W D hg (m + 1) measurable_const measurable_const measurable_fst measurable_snd)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod _ (by exact (hF.comp (MeasurableEquiv.measurable _)).aemeasurable)]
  refine lintegral_congr fun b => ?_
  have hsnoc : ∀ xs : Fin m → α,
      List.ofFn ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m)).symm (b, xs)) =
        List.ofFn xs ++ [b] := by
    intro xs
    have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m)).symm (b, xs) =
        Fin.snoc xs b := by
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp [Fin.insertNthEquiv, Fin.insertNth_last']
    rw [this, List.ofFn_succ']
    simp
  unfold bsdf
  have hfin : ENNReal.ofReal (z b) ≠ ∞ := ENNReal.ofReal_ne_top
  -- the BSDF integrand, as a function of the inner directions
  have key : ∀ (g : α → ℝ≥0∞), Measurable g → ∀ xs : Fin m → α,
      (∫⁻ us : Fin (m + 1) → ℝ, W D g 0 (a :: (List.ofFn xs ++ [b])) (List.ofFn us)
        ∂Measure.pi fun _ => base) =
      (ENNReal.ofReal (z b) * g b) * ∫⁻ u : Fin (m + 1) → ℝ,
        ENNReal.ofReal (density D.dir D.side K n z (a :: (List.ofFn xs ++ [b])) (List.ofFn u))
          ∂Measure.pi fun i => nu (D.side ((a :: (List.ofFn xs ++ [b]))[i.val]'(by simp)) ==
            D.side ((a :: (List.ofFn xs ++ [b]))[i.val + 1]'(by simp; omega))) := by
    intro g hg xs
    set ws := a :: (List.ofFn xs ++ [b]) with hws
    have hlen : ws.length = m + 2 := by simp [hws]
    set ρ : Fin (m + 1) → ℝ → ℝ≥0∞ := fun i => rho (D.side (ws[i.val]'(by omega)) ==
      D.side (ws[i.val + 1]'(by omega))) with hρ
    have hρm : ∀ i, Measurable (ρ i) := fun i => meas_rho _
    have hsf : ∀ i, SigmaFinite (base.withDensity (ρ i)) := fun i => by
      simp only [hρ]
      rw [← nu_eq]; infer_instance
    have hmeasW : Measurable fun u : Fin (m + 1) → ℝ => W D g 0 ws (List.ofFn u) := by
      have := meas_W D hg (m + 1) (β := Fin (m + 1) → ℝ) (a := fun _ => 0) (w := fun _ => a)
        (ys := fun _ => Fin.snoc xs b) (us := id) measurable_const measurable_const measurable_const
        measurable_id
      have e : List.ofFn (Fin.snoc xs b : Fin (m + 1) → α) = List.ofFn xs ++ [b] := by
        rw [List.ofFn_succ']; simp
      simp only [hws, ← e]
      exact this
    have hdens : Measurable fun u : Fin (m + 1) → ℝ =>
        ENNReal.ofReal (density D.dir D.side K n z ws (List.ofFn u)) := by
      have hh : ∀ (ws : List α) (k : ℕ) (c : (Fin k → ℝ) → ℝ), Measurable c →
          ∀ us : (Fin k → ℝ) → List ℝ, (∃ l : List (Fin k), ∀ u, us u = l.map u) →
          Measurable fun u => heights D.dir D.side 0 (c u) ws (us u) := by
        intro ws k
        induction ws with
        | nil => intro c _ us _; simp only [heights]; exact measurable_const
        | cons w ws ih =>
          intro c hc us ⟨l, hl⟩
          cases ws with
          | nil =>
            cases l with
            | nil =>
              simp only [hl, List.map_nil, heights]
              exact meas_attn D measurable_const hc measurable_const
            | cons i l => simp only [hl, List.map_cons, heights]; exact measurable_const
          | cons w' ws =>
            cases l with
            | nil => simp only [hl, List.map_nil, heights]; exact measurable_const
            | cons i l =>
              have hi : Measurable fun u : Fin k → ℝ => u i := measurable_pi_apply i
              simp only [hl, List.map_cons, heights]
              refine (meas_attn D measurable_const hc hi.log).mul ?_
              split_ifs
              · exact ih _ hi.log (fun u => l.map u) ⟨l, fun _ => rfl⟩
              · exact hi.inv.mul (ih _ (measurable_const.sub hi).log (fun u => l.map u)
                  ⟨l, fun _ => rfl⟩)
      have := hh ws (m + 1) (fun _ => 0) measurable_const (fun u => List.ofFn u)
        ⟨List.finRange (m + 1), fun u => by rw [List.ofFn_eq_map]⟩
      unfold density
      exact (((this.mul_const _).mul_const _).div_const _).ennreal_ofReal
    have hpi : (Measure.pi fun i => nu (D.side (ws[i.val]'(by omega)) ==
        D.side (ws[i.val + 1]'(by omega)))) = Measure.pi fun i => base.withDensity (ρ i) := by
      congr 1
      funext i
      exact nu_eq _
    rw [hpi, lintegral_pi_withDensity (m + 1) ρ hρm _ hdens, ← lintegral_const_mul]
    · refine lintegral_congr_ae ?_
      have hae : ∀ᵐ u ∂Measure.pi (fun _ : Fin (m + 1) => base), ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
        ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae).eventually
          (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [hae] with u hu
      have h := W_eq D K n z g hK hz hq b (List.ofFn xs) a (List.ofFn u) 0 (by simp)
        (fun v hv => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
          exact hu i)
      have hz1 := zip_ofFn D.side ws hlen u
      simp only [hws, List.tail_cons] at hz1
      rw [hz1] at h
      have hd : 0 ≤ density D.dir D.side K n z ws (List.ofFn u) := by
        unfold density
        refine div_nonneg (mul_nonneg (mul_nonneg (heights_nonneg D _ _ _ fun v hv => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
          exact hu i) ?_) ?_) ?_
        · clear hz1 h hmeasW hdens hpi hsf hρm
          generalize ws = l
          induction l with
          | nil => simp [kernels]
          | cons x l ih =>
            cases l with
            | nil => simp [kernels]
            | cons y l => exact mul_nonneg (hK _ _) ih
        · refine List.prod_nonneg fun c hc => ?_
          obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
          exact sq_nonneg _
        · refine List.prod_nonneg fun c hc => ?_
          obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
          exact (hz v).le
      rw [← h]
      simp only [density, hws, hρ, List.tail_cons]
      rw [mul_comm (ENNReal.ofReal (z b)) (g b)]
      rw [ENNReal.ofReal_mul (by simpa [density, hws] using hd)]
      ring
    · exact (Finset.measurable_prod _ fun i _ => (hρm i).comp (measurable_pi_apply i)).mul hdens
  have hin : ∀ xs : Fin m → α, (∫⁻ us : Fin (m + 1) → ℝ, W D g 0 (a :: List.ofFn
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m)).symm (b, xs)))
      (List.ofFn us) ∂Measure.pi fun _ => base) =
      ∫⁻ us : Fin (m + 1) → ℝ, W D g 0 (a :: (List.ofFn xs ++ [b])) (List.ofFn us)
        ∂Measure.pi fun _ => base := fun xs => by rw [hsnoc]
  rw [lintegral_congr hin, lintegral_congr (key g hg)]
  set f : (Fin m → α) → ℝ≥0∞ := fun xs => ∫⁻ u : Fin (m + 1) → ℝ,
    ENNReal.ofReal (density D.dir D.side K n z (a :: (List.ofFn xs ++ [b])) (List.ofFn u))
      ∂Measure.pi fun i => nu (D.side ((a :: (List.ofFn xs ++ [b]))[i.val]'(by simp)) ==
        D.side ((a :: (List.ofFn xs ++ [b]))[i.val + 1]'(by simp; omega))) with hfdef
  have hf : Measurable f := by
    have hW1 : Measurable fun q : (Fin m → α) × (Fin (m + 1) → ℝ) =>
        W D (fun _ => 1) 0 (a :: (List.ofFn q.1 ++ [b])) (List.ofFn q.2) := by
      have := meas_W D (g := fun _ => 1) measurable_const (m + 1)
        (β := (Fin m → α) × (Fin (m + 1) → ℝ)) (a := fun _ => 0) (w := fun _ => a)
        (ys := fun q => Fin.snoc q.1 b) (us := Prod.snd) measurable_const measurable_const
        (Measurable.of_eval fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_fst)
        measurable_snd
      have e : ∀ xs : Fin m → α, List.ofFn (Fin.snoc xs b : Fin (m + 1) → α) =
          List.ofFn xs ++ [b] := fun xs => by rw [List.ofFn_succ']; simp
      simpa only [e] using this
    have h1 := Measurable.lintegral_prod_right' (ν := Measure.pi fun _ : Fin (m + 1) => base) hW1
    have e : f = fun xs => (ENNReal.ofReal (z b))⁻¹ * ∫⁻ u : Fin (m + 1) → ℝ,
        W D (fun _ => 1) 0 (a :: (List.ofFn xs ++ [b])) (List.ofFn u) ∂Measure.pi fun _ => base := by
      funext xs
      rw [key (fun _ => 1) measurable_const xs, mul_one, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (hz b)).ne' hfin, one_mul]
    rw [e]
    exact h1.const_mul _
  rw [lintegral_const_mul _ hf]
  ring

end MtlxSpec.LightBsdf.WalkLaw
