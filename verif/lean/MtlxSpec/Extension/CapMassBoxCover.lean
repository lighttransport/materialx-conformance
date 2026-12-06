import Mathlib

/-!
EXT-SUPPORT: EXT-001 — box covers bound the cap-mass sliver (gap 1 of the kernel
cap-mass proof, see `doc/validation/cap-mass-box-cover.md`).

Abstract statement: if the sampling coordinates `Y : Ω → ℝ × ℝ` have the uniform law
on the rectangle `[0,1] × [0,L]`, and the bad set `Gᶜ` lies in the preimage of a
finite union of boxes, then `μ Gᶜ ≤ (Σ area) / L`.  Nothing about GGX is used; the
geometric content (`c < ρ ⇒ the sample lies in an unsafe box`) is a separate step.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MeasureTheory Set

/-- A closed axis-parallel box `[u0,u1] × [p0,p1]`. -/
structure Box where
  u0 : ℝ
  u1 : ℝ
  p0 : ℝ
  p1 : ℝ

/-- Its point set. -/
def Box.set (b : Box) : Set (ℝ × ℝ) := Icc b.u0 b.u1 ×ˢ Icc b.p0 b.p1

/-- Its area (negative extents count as zero). -/
noncomputable def Box.area (b : Box) : ℝ := max 0 (b.u1 - b.u0) * max 0 (b.p1 - b.p0)

theorem Box.measurableSet (b : Box) : MeasurableSet b.set :=
  measurableSet_Icc.prod measurableSet_Icc

theorem Box.volume_le (b : Box) : volume b.set ≤ ENNReal.ofReal b.area := by
  unfold Box.set Box.area
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.ofReal_mul (le_max_left _ _)]
  gcongr <;> exact le_max_right _ _

/-- Union of a finite list of boxes. -/
def boxUnion (bs : List Box) : Set (ℝ × ℝ) := ⋃ b ∈ bs, b.set

theorem boxUnion_measurable (bs : List Box) : MeasurableSet (boxUnion bs) :=
  MeasurableSet.biUnion (List.finite_toSet bs).countable (fun b _ => b.measurableSet)

/-- Total area of a box list. -/
noncomputable def totalArea (bs : List Box) : ℝ := (bs.map Box.area).sum

theorem Box.area_nonneg (b : Box) : 0 ≤ b.area :=
  mul_nonneg (le_max_left _ _) (le_max_left _ _)

theorem totalArea_nonneg (bs : List Box) : 0 ≤ totalArea bs := by
  unfold totalArea
  induction bs with
  | nil => simp
  | cons b t ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg b.area_nonneg ih

theorem volume_boxUnion_le (bs : List Box) :
    volume (boxUnion bs) ≤ ENNReal.ofReal (totalArea bs) := by
  induction bs with
  | nil => simp [boxUnion, totalArea]
  | cons b t ih =>
    have hu : boxUnion (b :: t) = b.set ∪ boxUnion t := by
      simp [boxUnion]
    rw [hu]
    refine le_trans (measure_union_le _ _) ?_
    have : totalArea (b :: t) = b.area + totalArea t := by
      simp [totalArea]
    rw [this, ENNReal.ofReal_add b.area_nonneg (totalArea_nonneg t)]
    exact add_le_add b.volume_le ih

/-- The measure-theoretic link: uniform law on `[0,1] × [0,L]`, bad set covered by
boxes, hence `μ Gᶜ ≤ totalArea / L`. -/
theorem measure_bad_le_of_boxes
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Y : Ω → ℝ × ℝ}
    (hY : Measurable Y) {L : ℝ} (hL : 0 < L)
    (hlaw : μ.map Y = ENNReal.ofReal (1 / L) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L))
    {Bad : Set Ω} (bs : List Box) (hcov : Bad ⊆ Y ⁻¹' boxUnion bs) :
    μ Bad ≤ ENNReal.ofReal (totalArea bs / L) := by
  calc μ Bad ≤ μ (Y ⁻¹' boxUnion bs) := measure_mono hcov
    _ = (μ.map Y) (boxUnion bs) := (Measure.map_apply hY (boxUnion_measurable bs)).symm
    _ = ENNReal.ofReal (1 / L) * volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L)
          (boxUnion bs) := by rw [hlaw]; rfl
    _ ≤ ENNReal.ofReal (1 / L) * volume (boxUnion bs) := by
        exact mul_le_mul_right (Measure.restrict_le_self _) _
    _ ≤ ENNReal.ofReal (1 / L) * ENNReal.ofReal (totalArea bs) := by
        gcongr; exact volume_boxUnion_le bs
    _ = ENNReal.ofReal (totalArea bs / L) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Real-valued form, ready for `hm : (μ Gᶜ).toReal ≤ …`. -/
theorem toReal_bad_le_of_boxes
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Y : Ω → ℝ × ℝ}
    (hY : Measurable Y) {L : ℝ} (hL : 0 < L)
    (hlaw : μ.map Y = ENNReal.ofReal (1 / L) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L))
    {Bad : Set Ω} (bs : List Box) (hcov : Bad ⊆ Y ⁻¹' boxUnion bs)
    {β : ℝ} (hβ : totalArea bs / L ≤ β) :
    (μ Bad).toReal ≤ β := by
  have h := measure_bad_le_of_boxes μ hY hL hlaw bs hcov
  have hfin : μ Bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 h
  rw [ENNReal.toReal_ofReal (div_nonneg (totalArea_nonneg bs) hL.le)] at this
  linarith

/-- Variant needing the cover only on the support `[0,1] × [0,L]` of the law. -/
theorem toReal_bad_le_of_boxes_supp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Y : Ω → ℝ × ℝ}
    (hY : Measurable Y) {L : ℝ} (hL : 0 < L)
    (hlaw : μ.map Y = ENNReal.ofReal (1 / L) •
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L))
    {Bad : Set Ω} (bs : List Box)
    (hcov : ∀ ω, Y ω ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L → ω ∈ Bad → Y ω ∈ boxUnion bs)
    {β : ℝ} (hβ : totalArea bs / L ≤ β) :
    (μ Bad).toReal ≤ β := by
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L with hR
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hnull : μ (Y ⁻¹' Rᶜ) = 0 := by
    rw [← Measure.map_apply hY hRm.compl, hlaw]
    simp [Measure.restrict_apply hRm.compl]
  have hsub : Bad ⊆ Y ⁻¹' boxUnion bs ∪ Y ⁻¹' Rᶜ := by
    intro ω hω
    by_cases h : Y ω ∈ R
    · exact Or.inl (hcov ω h hω)
    · exact Or.inr h
  have h1 : μ Bad ≤ ENNReal.ofReal (totalArea bs / L) := by
    calc μ Bad ≤ μ (Y ⁻¹' boxUnion bs ∪ Y ⁻¹' Rᶜ) := measure_mono hsub
      _ ≤ μ (Y ⁻¹' boxUnion bs) + μ (Y ⁻¹' Rᶜ) := measure_union_le _ _
      _ = μ (Y ⁻¹' boxUnion bs) := by rw [hnull, add_zero]
      _ ≤ ENNReal.ofReal (totalArea bs / L) :=
          measure_bad_le_of_boxes μ hY hL hlaw bs (subset_refl _)
  have hfin : μ Bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).2 h1
  rw [ENNReal.toReal_ofReal (div_nonneg (totalArea_nonneg bs) hL.le)] at this
  linarith

end MtlxSpec.LobeError
