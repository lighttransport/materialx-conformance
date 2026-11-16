import MtlxSpec.VndfGridCoupling

/-! Exact two-dimensional finite-grid region reserves.
SPEC: MaterialX.PBRSpec.md L319-350
A bounded-response premise is required; no arbitrary native BSDF is assumed
unit bounded. Candidate rectangles are not a classification of all bad cells.
-/
namespace MtlxSpec.Certified
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure GridRectangle where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat
  deriving Repr, DecidableEq

def GridRectangle.Valid (r : GridRectangle) (count : Nat) : Prop :=
  r.x0 ≤ r.x1 ∧ r.x1 ≤ count ∧ r.y0 ≤ r.y1 ∧ r.y1 ≤ count

def GridRectangle.Contains (r : GridRectangle) (i j : Nat) : Prop :=
  r.x0 ≤ i ∧ i < r.x1 ∧ r.y0 ≤ j ∧ j < r.y1

instance (r : GridRectangle) (i j : Nat) : Decidable (r.Contains i j) :=
  inferInstanceAs (Decidable (r.x0 ≤ i ∧ i < r.x1 ∧ r.y0 ≤ j ∧ j < r.y1))

instance (r : GridRectangle) (count : Nat) : Decidable (r.Valid count) :=
  inferInstanceAs (Decidable (r.x0 ≤ r.x1 ∧ r.x1 ≤ count ∧ r.y0 ≤ r.y1 ∧ r.y1 ≤ count))

def GridRectangle.mass (r : GridRectangle) (count : Nat) : Rat :=
  (((r.x1-r.x0)*(r.y1-r.y0):Nat):Rat)/(count:Rat)^2

noncomputable def rectangleIndicator (r : GridRectangle) (i j : Nat) : ℝ := if r.Contains i j then 1 else 0
noncomputable def maskRectangle (r : GridRectangle) (f : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  if r.Contains i j then 0 else f i j
noncomputable def rectangleContribution (r : GridRectangle) (f : Nat → Nat → ℝ) (count : Nat) : ℝ :=
  jointGridAverage count (fun i j => if r.Contains i j then f i j else 0)

private theorem intervalIndicator_sum (count a b : Nat) (hb : b ≤ count) :
    (∑ i ∈ Finset.range count, if a ≤ i ∧ i < b then (1:ℝ) else 0)=((b-a:Nat):ℝ) := by
  have he : (Finset.range count).filter (fun i => a ≤ i ∧ i < b)=Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter,he]
  simp

theorem rectangleIndicator_product (r : GridRectangle) (i j : Nat) :
    rectangleIndicator r i j=(if r.x0 ≤ i ∧ i < r.x1 then (1:ℝ) else 0)*(if r.y0 ≤ j ∧ j < r.y1 then 1 else 0) := by
  have he : r.Contains i j ↔ (r.x0 ≤ i ∧ i < r.x1) ∧ (r.y0 ≤ j ∧ j < r.y1) := by
    unfold GridRectangle.Contains
    tauto
  unfold rectangleIndicator
  simp only [he]
  split_ifs <;> simp_all

theorem rectangle_mass_exact (r : GridRectangle) (count : Nat) (hr : r.Valid count) :
    jointGridAverage count (rectangleIndicator r)=(r.mass count:ℝ) := by
  unfold jointGridAverage
  simp_rw [rectangleIndicator_product]
  simp_rw [← Finset.mul_sum]
  rw [intervalIndicator_sum count r.y0 r.y1 hr.2.2.2,← Finset.sum_mul,
    intervalIndicator_sum count r.x0 r.x1 hr.2.1]
  simp [GridRectangle.mass,Nat.cast_mul]

theorem jointGridAverage_add (count : Nat) (f g : Nat → Nat → ℝ) :
    jointGridAverage count (fun i j => f i j+g i j)=jointGridAverage count f+jointGridAverage count g := by
  simp [jointGridAverage,Finset.sum_add_distrib,add_div]

theorem jointGridAverage_mul_const (count : Nat) (B : ℝ) (f : Nat → Nat → ℝ) :
    jointGridAverage count (fun i j => B*f i j)=B*jointGridAverage count f := by
  simp_rw [jointGridAverage,← Finset.mul_sum]
  ring

theorem rectangle_contribution_bounds (r : GridRectangle) (count : Nat) (hr : r.Valid count)
    (f : Nat → Nat → ℝ) (B : ℝ)
    (hf : ∀ i < count, ∀ j < count, r.Contains i j → 0 ≤ f i j ∧ f i j ≤ B) :
    0 ≤ rectangleContribution r f count ∧ rectangleContribution r f count ≤ B*(r.mass count:ℝ) := by
  have hlo := jointGridAverage_mono count (fun _ _ => 0) (fun i j => if r.Contains i j then f i j else 0)
    (by intro i hi j hj;split_ifs with h;exact (hf i hi j hj h).1;exact le_rfl)
  have hhi := jointGridAverage_mono count (fun i j => if r.Contains i j then f i j else 0)
    (fun i j => B*rectangleIndicator r i j)
    (by intro i hi j hj;unfold rectangleIndicator;split_ifs with h;simpa using (hf i hi j hj h).2;simp)
  rw [jointGridAverage_mul_const,rectangle_mass_exact r count hr] at hhi
  have hzero : jointGridAverage count (fun _ _ => (0:ℝ))=0 := by simp [jointGridAverage]
  rw [hzero] at hlo
  exact ⟨hlo,hhi⟩

theorem rectangle_average_split (r : GridRectangle) (count : Nat) (f : Nat → Nat → ℝ) :
    jointGridAverage count f=rectangleContribution r f count+jointGridAverage count (maskRectangle r f) := by
  have he : f=(fun i j => (if r.Contains i j then f i j else 0)+maskRectangle r f i j) := by
    funext i j
    unfold maskRectangle
    split_ifs <;> simp
  conv_lhs => rw [he]
  exact jointGridAverage_add count _ _

theorem rectangle_mask_reserve (r : GridRectangle) (count : Nat) (hr : r.Valid count)
    (f : Nat → Nat → ℝ) (B : ℝ)
    (hf : ∀ i < count, ∀ j < count, r.Contains i j → 0 ≤ f i j ∧ f i j ≤ B) :
    jointGridAverage count (maskRectangle r f) ≤ jointGridAverage count f ∧
    jointGridAverage count f ≤ jointGridAverage count (maskRectangle r f)+B*(r.mass count:ℝ) := by
  have hb := rectangle_contribution_bounds r count hr f B hf
  rw [rectangle_average_split r count f]
  constructor <;> linarith

theorem rectangle_hybrid_enclosure (r : GridRectangle) (count : Nat) (hr : r.Valid count)
    (f lower upper : Nat → Nat → ℝ) (B : ℝ)
    (hbad : ∀ i < count, ∀ j < count, r.Contains i j → 0 ≤ f i j ∧ f i j ≤ B)
    (hgood : ∀ i < count, ∀ j < count, ¬r.Contains i j → lower i j ≤ f i j ∧ f i j ≤ upper i j) :
    jointGridAverage count (maskRectangle r lower) ≤ jointGridAverage count f ∧
    jointGridAverage count f ≤ jointGridAverage count (maskRectangle r upper)+B*(r.mass count:ℝ) := by
  have hm := rectangle_mask_reserve r count hr f B hbad
  have hlo := jointGridAverage_mono count (maskRectangle r lower) (maskRectangle r f)
    (by intro i hi j hj;unfold maskRectangle;split_ifs with h;exact le_rfl;exact (hgood i hi j hj h).1)
  have hhi := jointGridAverage_mono count (maskRectangle r f) (maskRectangle r upper)
    (by intro i hi j hj;unfold maskRectangle;split_ifs with h;exact le_rfl;exact (hgood i hi j hj h).2)
  constructor <;> linarith [hm.1,hm.2]


theorem two_rectangle_reserve (r s : GridRectangle) (count : Nat) (hr : r.Valid count) (hs : s.Valid count)
    (f : Nat → Nat → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ i<count, ∀ j<count, 0 ≤ f i j ∧ f i j ≤ B) :
    jointGridAverage count (maskRectangle s (maskRectangle r f)) ≤ jointGridAverage count f ∧
    jointGridAverage count f ≤ jointGridAverage count (maskRectangle s (maskRectangle r f))+
      B*((r.mass count:ℝ)+(s.mass count:ℝ)) := by
  have hfirst := rectangle_mask_reserve r count hr f B (fun i hi j hj _ => hf i hi j hj)
  have hmasked : ∀ i<count, ∀ j<count, 0 ≤ maskRectangle r f i j ∧ maskRectangle r f i j ≤ B := by
    intro i hi j hj
    unfold maskRectangle
    split_ifs
    · exact ⟨le_rfl,hB⟩
    · exact hf i hi j hj
  have hsecond := rectangle_mask_reserve s count hs (maskRectangle r f) B (fun i hi j hj _ => hmasked i hi j hj)
  constructor <;> nlinarith [hfirst.1,hfirst.2,hsecond.1,hsecond.2]

def vndfTailRectangle : GridRectangle := ⟨0,16777216,16777152,16777216⟩
def vndfCancellationCandidate : GridRectangle := ⟨8380416,8396800,16760832,16777216⟩

theorem vndfTailRectangle_valid : vndfTailRectangle.Valid 16777216 := by
  norm_num [vndfTailRectangle,GridRectangle.Valid]

theorem vndfCancellationCandidate_valid : vndfCancellationCandidate.Valid 16777216 := by
  norm_num [vndfCancellationCandidate,GridRectangle.Valid]

theorem vndfTailRectangle_mass : vndfTailRectangle.mass 16777216=1/262144 := by
  norm_num [vndfTailRectangle,GridRectangle.mass]

theorem vndfCancellationCandidate_mass : vndfCancellationCandidate.mass 16777216=1/1048576 := by
  norm_num [vndfCancellationCandidate,GridRectangle.mass]

theorem vndfCandidate_contains_observed_case : vndfCancellationCandidate.Contains 8388608 (0xffffbf00/256) := by
  norm_num [vndfCancellationCandidate,GridRectangle.Contains]

theorem vndfCandidate_total_mass : vndfTailRectangle.mass 16777216+vndfCancellationCandidate.mass 16777216=5/1048576 := by
  rw [vndfTailRectangle_mass,vndfCancellationCandidate_mass]
  norm_num

theorem vndfCandidate_unit_response_reserve (f : Nat → Nat → ℝ)
    (hf : ∀ i<16777216, ∀ j<16777216, 0 ≤ f i j ∧ f i j ≤ 1) :
    jointGridAverage 16777216 (maskRectangle vndfCancellationCandidate (maskRectangle vndfTailRectangle f)) ≤
      jointGridAverage 16777216 f ∧
    jointGridAverage 16777216 f ≤
      jointGridAverage 16777216 (maskRectangle vndfCancellationCandidate (maskRectangle vndfTailRectangle f))+5/1048576 := by
  have h := two_rectangle_reserve vndfTailRectangle vndfCancellationCandidate 16777216
    vndfTailRectangle_valid vndfCancellationCandidate_valid f 1 (by norm_num) hf
  simpa only [← Rat.cast_add,vndfCandidate_total_mass,Rat.cast_div,Rat.cast_ofNat,one_mul] using h

end MtlxSpec.Certified
