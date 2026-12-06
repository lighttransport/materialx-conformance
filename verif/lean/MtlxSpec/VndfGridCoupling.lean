import MtlxSpec.VndfMeasureTransport
import MtlxSpec.UniformGridBounds

/-!
# Finite-grid coupling for VNDF integration
SPEC: MaterialX.PBRSpec.md L319-350
The continuous null-pole proof cannot discard a finite height row. This module
keeps that row in the discrete average. Uniform grid laws do not assert PCG
state uniformity or independence of consecutive PRNG outputs.
-/
namespace MtlxSpec.Certified
open MeasureTheory intervalIntegral
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def jointGridAverage (count : Nat) (response : Nat → Nat → ℝ) : ℝ :=
  (∑ i ∈ Finset.range count, ∑ j ∈ Finset.range count, response i j)/(count:ℝ)^2

noncomputable def gridPoleContribution (count : Nat) (response : Nat → Nat → ℝ) : ℝ :=
  (∑ i ∈ Finset.range count, response i 0)/(count:ℝ)^2

theorem jointGridIndex_integral (count : Nat) (hc : 0<count) (response : Nat → Nat → ℝ) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      response (uniformGridIndex count u) (uniformGridIndex count v))=
      jointGridAverage count response := by
  simp_rw [uniformGridIndex_integral count hc]
  change (∫ u in (0:ℝ)..1, (fun i => (∑ j ∈ Finset.range count, response i j)/(count:ℝ)) (uniformGridIndex count u))=_
  rw [uniformGridIndex_integral count hc (fun i => (∑ j ∈ Finset.range count, response i j)/(count:ℝ))]
  unfold jointGridAverage
  rw [← Finset.sum_div]
  ring

theorem jointGridAverage_mono (count : Nat) (lower upper : Nat → Nat → ℝ)
    (h : ∀ i<count, ∀ j<count, lower i j≤upper i j) :
    jointGridAverage count lower≤jointGridAverage count upper := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)

theorem gridPoleContribution_bounds (count : Nat) (hc : 0<count) (response : Nat → Nat → ℝ)
    (h : ∀ i<count, 0≤response i 0 ∧ response i 0≤1) :
    0≤gridPoleContribution count response ∧ gridPoleContribution count response≤1/(count:ℝ) := by
  have hn : (0:ℝ)<count := by exact_mod_cast hc
  have hlo : 0≤∑ i ∈ Finset.range count, response i 0 :=
    Finset.sum_nonneg (fun i hi => (h i (Finset.mem_range.mp hi)).1)
  have hhi : (∑ i ∈ Finset.range count, response i 0)≤(count:ℝ) := by
    calc
      _ ≤ ∑ i ∈ Finset.range count, (1:ℝ) := Finset.sum_le_sum (fun i hi => (h i (Finset.mem_range.mp hi)).2)
      _ = _ := by simp
  refine ⟨div_nonneg hlo (sq_nonneg _),?_⟩
  unfold gridPoleContribution
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  calc
    _ ≤ (count:ℝ) := hhi
    _ = 1/(count:ℝ)*(count:ℝ)^2 := by field_simp

theorem jointGridAverage_split_pole (count : Nat) (hc : 0<count) (response : Nat → Nat → ℝ) :
    jointGridAverage count response=
      gridPoleContribution count response+
        jointGridAverage count (fun i j => if j=0 then 0 else response i j) := by
  have hs (i : Nat) : (∑ j ∈ Finset.range count, response i j)=
      response i 0+∑ j ∈ Finset.range count, if j=0 then 0 else response i j := by
    calc
      _ = ∑ j ∈ Finset.range count, ((if j=0 then response i 0 else 0)+(if j=0 then 0 else response i j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        split_ifs <;> simp_all
      _ = _ := by rw [Finset.sum_add_distrib];simp [hc]
  unfold jointGridAverage gridPoleContribution
  simp_rw [hs]
  rw [Finset.sum_add_distrib,add_div]

theorem grid24PoleContribution_bounds (response : Nat → Nat → ℝ)
    (h : ∀ i<16777216, 0≤response i 0 ∧ response i 0≤1) :
    0≤gridPoleContribution 16777216 response ∧
      gridPoleContribution 16777216 response≤(1:ℝ)/16777216 :=
  gridPoleContribution_bounds 16777216 (by norm_num) response h


theorem jointUniform24Input_integral (response : Binary32.Bits → Binary32.Bits → ℝ) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, response (uniform24Input u) (uniform24Input v))=
      jointGridAverage 16777216 (fun i j => response (uniform24Bits i) (uniform24Bits j)) :=
  jointGridIndex_integral 16777216 (by norm_num) (fun i j => response (uniform24Bits i) (uniform24Bits j))

theorem jointGridAverage_const (count : Nat) (hc : 0<count) (c : ℝ) :
    jointGridAverage count (fun _ _ => c)=c := by
  have hn : (count:ℝ)≠0 := by exact_mod_cast hc.ne'
  simp [jointGridAverage]
  field_simp

theorem jointGridAverage_enclosure (count : Nat) (response lower upper : Nat → Nat → ℝ)
    (h : ∀ i<count, ∀ j<count, lower i j≤response i j ∧ response i j≤upper i j) :
    jointGridAverage count lower≤jointGridAverage count response ∧
      jointGridAverage count response≤jointGridAverage count upper := by
  exact ⟨jointGridAverage_mono count lower response (fun i hi j hj => (h i hi j hj).1),
    jointGridAverage_mono count response upper (fun i hi j hj => (h i hi j hj).2)⟩

theorem jointGridAverage_bounds (count : Nat) (hc : 0<count) (response : Nat → Nat → ℝ) (lo hi : ℝ)
    (h : ∀ i<count, ∀ j<count, lo≤response i j ∧ response i j≤hi) :
    lo≤jointGridAverage count response ∧ jointGridAverage count response≤hi := by
  have he := jointGridAverage_enclosure count response (fun _ _ => lo) (fun _ _ => hi) h
  simpa only [jointGridAverage_const count hc] using he

theorem jointGridAverage_pole_reserve (count : Nat) (hc : 0<count) (response : Nat → Nat → ℝ)
    (h : ∀ i<count, 0≤response i 0 ∧ response i 0≤1) :
    jointGridAverage count (fun i j => if j=0 then 0 else response i j)≤jointGridAverage count response ∧
    jointGridAverage count response≤jointGridAverage count (fun i j => if j=0 then 0 else response i j)+1/(count:ℝ) := by
  have hp := gridPoleContribution_bounds count hc response h
  rw [jointGridAverage_split_pole count hc response]
  constructor <;> linarith


theorem jointGridAverage_pole_mass (count : Nat) (hc : 0<count) :
    jointGridAverage count (fun _ j => if j=0 then 1 else 0)=1/(count:ℝ) := by
  have hn : (count:ℝ)≠0 := by exact_mod_cast hc.ne'
  simp [jointGridAverage,hc]
  field_simp

theorem uniform24Input_pair_bounds (u v : ℝ) (hu0 : 0≤u) (hu1 : u≤1) (hv0 : 0≤v) (hv1 : v≤1) :
    u-(1:ℝ)/16777216≤(Binary32.value (uniform24Input u):ℝ) ∧
    (Binary32.value (uniform24Input u):ℝ)≤u ∧
    v-(1:ℝ)/16777216≤(Binary32.value (uniform24Input v):ℝ) ∧
    (Binary32.value (uniform24Input v):ℝ)≤v := by
  exact ⟨(uniform24Input_bounds u hu0 hu1).1,(uniform24Input_bounds u hu0 hu1).2,
    (uniform24Input_bounds v hv0 hv1).1,(uniform24Input_bounds v hv0 hv1).2⟩

end MtlxSpec.Certified

namespace MtlxSpec.Transport
open Real

theorem capSample_pole (view : Vec) (u : ℝ) : capSample view u 0=![0,0,1] := by
  simp [capSample,capPoint,capZ]

theorem anisotropicCapHalf_pole_independent (ax ay : ℝ) (view : Vec) (u w : ℝ) :
    anisotropicCapHalf ax ay view u 0=anisotropicCapHalf ax ay view w 0 := by
  simp [anisotropicCapHalf,anisotropicCapRaw,capSample_pole]

end MtlxSpec.Transport
