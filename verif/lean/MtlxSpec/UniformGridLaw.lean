import MtlxSpec.Uniform24Encoding
import Mathlib.MeasureTheory.Function.Floor

/-! Floor quantization of a real uniform input gives exactly the finite uniform
average. Endpoint policy is explicit and does not change the integral. -/
namespace MtlxSpec.Certified
open MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def uniformGridIndex (count : Nat) (u : ℝ) : Nat :=
  min (count-1) ⌊max 0 u*(count:ℝ)⌋₊

theorem uniformGridIndex_lt (count : Nat) (hc : 0<count) (u : ℝ) :
    uniformGridIndex count u<count :=
  (min_le_left _ _).trans_lt (by omega)

theorem uniformGridIndex_measurable (count : Nat) : Measurable (uniformGridIndex count) := by
  have hf : Measurable (fun u : ℝ => ⌊max 0 u*(count:ℝ)⌋₊) :=
    ((measurable_const.max measurable_id).mul measurable_const).nat_floor
  exact (measurable_of_countable (fun k => min (count-1) k)).comp hf

theorem uniformGridIndex_cell (count k : Nat) (hc : 0<count) (hk : k<count)
    (u : ℝ) (hu : u ∈ Ico ((k:ℝ)/count) (((k+1:Nat):ℝ)/count)) :
    uniformGridIndex count u=k := by
  have hcr : (0:ℝ)<count := by exact_mod_cast hc
  have hu0 : 0≤u := (div_nonneg (by positivity) hcr.le).trans hu.1
  have hlo : (k:ℝ)≤u*count := (div_le_iff₀ hcr).mp hu.1
  have hhi : u*count<(k:ℝ)+1 := by
    have h := (lt_div_iff₀ hcr).mp hu.2
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hf : ⌊u*(count:ℝ)⌋₊=k := (Nat.floor_eq_iff (mul_nonneg hu0 hcr.le)).mpr ⟨hlo,hhi⟩
  simp only [uniformGridIndex,max_eq_right hu0,hf,min_eq_right (show k≤count-1 by omega)]

theorem uniformGridIndex_integral (count : Nat) (hc : 0<count) (response : Nat → ℝ) :
    (∫ u in (0:ℝ)..1, response (uniformGridIndex count u))=
      (∑ k ∈ Finset.range count, response k)/(count:ℝ) := by
  have hcr : (0:ℝ)<count := by exact_mod_cast hc
  let endpoint : Nat → ℝ := fun k => (k:ℝ)/count
  let f : ℝ → ℝ := fun u => response (uniformGridIndex count u)
  have hab (k : Nat) : endpoint k≤endpoint (k+1) := by
    dsimp [endpoint]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hcr.le
  have heq (k : Nat) (hk : k<count) (u : ℝ) (hu : u ∈ Ioo (endpoint k) (endpoint (k+1))) :
      f u=response k := by
    exact congrArg response (uniformGridIndex_cell count k hc hk u ⟨hu.1.le,hu.2⟩)
  have hint (k : Nat) (hk : k<count) : IntervalIntegrable f volume (endpoint k) (endpoint (k+1)) := by
    apply (intervalIntegrable_const (c := response k)).congr_uIoo
    intro u hu
    have hu' : u ∈ Ioo (endpoint k) (endpoint (k+1)) := by simpa only [uIoo_of_le (hab k)] using hu
    exact (heq k hk u hu').symm
  have hcell (k : Nat) (hk : k<count) :
      (∫ u in endpoint k..endpoint (k+1), f u)=response k/(count:ℝ) := by
    rw [integral_congr_Ioo_of_le (hab k) (heq k hk),intervalIntegral.integral_const,smul_eq_mul]
    dsimp only [endpoint]
    push_cast
    field_simp
    ring
  have hsum := sum_integral_adjacent_intervals (a := endpoint) hint
  have hsum' : (∑ k ∈ Finset.range count, ∫ u in endpoint k..endpoint (k+1), f u)=∫ u in (0:ℝ)..1, f u := by
    simpa only [endpoint,Nat.cast_zero,zero_div,div_self (ne_of_gt hcr)] using hsum
  change (∫ u in (0:ℝ)..1, f u)=_
  rw [← hsum']
  calc
    _ = ∑ k ∈ Finset.range count, response k/(count:ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hcell k (Finset.mem_range.mp hk)
    _ = _ := (Finset.sum_div _ _ _).symm

noncomputable def uniform24Input (u : ℝ) : Binary32.Bits :=
  uniform24Bits (uniformGridIndex 16777216 u)

theorem uniform24Input_integral (response : Binary32.Bits → ℝ) :
    (∫ u in (0:ℝ)..1, response (uniform24Input u))=
      (∑ k ∈ Finset.range 16777216, response (uniform24Bits k))/(16777216:ℝ) :=
  uniformGridIndex_integral 16777216 (by norm_num) (fun k => response (uniform24Bits k))

end MtlxSpec.Certified
