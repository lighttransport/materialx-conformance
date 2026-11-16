import MtlxSpec.NormalHybridScale
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! A concrete measurable nearest/even input map on [0,1]. It is not an
identification with a renderer's multi-stage u/geometry/sqrt sampler. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def realFloorMagnitude (q : ℝ) : Nat := by
  classical
  exact floorSearch (fun m => decide ((magnitudeRat m:ℝ)≤q)) 0 maxFinite 32

noncomputable def realNearestMagnitude (q : ℝ) : Nat := by
  classical
  let lo := realFloorMagnitude q
  let l : ℝ := magnitudeRat lo
  let u : ℝ := magnitudeRat (lo+1)
  exact if lo=maxFinite then lo else if q-l<u-q then lo
    else if u-q<q-l then lo+1 else if lo%2=0 then lo else lo+1

theorem realFloorMagnitude_spec (q : ℝ) (hq : 0≤q) :
    realFloorMagnitude q≤maxFinite ∧ (magnitudeRat (realFloorMagnitude q):ℝ)≤q ∧
      (realFloorMagnitude q=maxFinite ∨ q<(magnitudeRat (realFloorMagnitude q+1):ℝ)) := by
  classical
  have hb := floorSearch_bounds (fun m => decide ((magnitudeRat m:ℝ)≤q)) 32 0 maxFinite (by norm_num [maxFinite])
  have hs := floorSearch_boundary (fun m => decide ((magnitudeRat m:ℝ)≤q)) 32 0 maxFinite
    (by norm_num [maxFinite]) (by simpa [magnitudeRat_zero] using hq) (by norm_num [maxFinite])
  refine ⟨hb.2,?_,?_⟩
  · simpa only [realFloorMagnitude,decide_eq_true_eq] using hs.1
  · rcases hs.2 with he | he
    · exact Or.inl he
    · exact Or.inr (by simpa [realFloorMagnitude] using he)

theorem realNearestMagnitude_le_max (q : ℝ) (hq : 0≤q) : realNearestMagnitude q≤maxFinite := by
  classical
  have hs := (realFloorMagnitude_spec q hq).1
  unfold realNearestMagnitude
  dsimp only
  split_ifs <;> omega

theorem realNearestMagnitude_nearest (q : ℝ) (hq : 0≤q) (m : Nat) (hm : m≤maxFinite) :
    |(magnitudeRat (realNearestMagnitude q):ℝ)-q|≤|(magnitudeRat m:ℝ)-q| := by
  classical
  obtain ⟨hbound,hlo,hhi⟩ := realFloorMagnitude_spec q hq
  have hmono : Monotone (fun m => (magnitudeRat m:ℝ)) := by
    intro a b hab
    change (magnitudeRat a:ℝ)≤(magnitudeRat b:ℝ)
    exact_mod_cast magnitudeRat_strictMono.monotone hab
  unfold realNearestMagnitude
  dsimp only
  split_ifs with he hleft hright heven
  · have hmv := hmono (show m≤realFloorMagnitude q by omega)
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith
  all_goals
    have hupper := hhi.resolve_left he
    have hstep : (magnitudeRat (realFloorMagnitude q):ℝ)<(magnitudeRat (realFloorMagnitude q+1):ℝ) := by
      exact_mod_cast magnitudeRat_strictMono (by omega : realFloorMagnitude q<realFloorMagnitude q+1)
    by_cases hml : m≤realFloorMagnitude q
    · have hmv := hmono hml
      rw [abs_of_nonpos (by linarith : (magnitudeRat m:ℝ)-q≤0),abs_le]
      constructor <;> linarith
    · have hmv := hmono (show realFloorMagnitude q+1≤m by omega)
      rw [abs_of_nonneg (by linarith : 0≤(magnitudeRat m:ℝ)-q),abs_le]
      constructor <;> linarith

private theorem realFloorSearch_measurable (fuel lo hi : Nat) :
    Measurable (fun q : ℝ => floorSearch (fun m => decide ((magnitudeRat m:ℝ)≤q)) lo hi fuel) := by
  classical
  induction fuel generalizing lo hi with
  | zero => exact measurable_const
  | succ fuel ih =>
    by_cases h : lo<hi
    · simpa only [floorSearch,if_pos h,decide_eq_true_eq,id_eq] using
        (ih ((lo+hi+1)/2) hi).ite (measurableSet_le measurable_const measurable_id)
          (ih lo ((lo+hi+1)/2-1))
    · simpa only [floorSearch,if_neg h] using (measurable_const : Measurable (fun _ : ℝ => lo))

theorem realFloorMagnitude_measurable : Measurable realFloorMagnitude :=
  realFloorSearch_measurable 32 0 maxFinite

theorem realNearestMagnitude_measurable : Measurable realNearestMagnitude := by
  classical
  have hf := realFloorMagnitude_measurable
  have hs : Measurable (fun q => realFloorMagnitude q+1) :=
    (measurable_of_countable (fun n : Nat => n+1)).comp hf
  have hl : Measurable (fun q => (magnitudeRat (realFloorMagnitude q):ℝ)) :=
    (measurable_of_countable (fun n : Nat => (magnitudeRat n:ℝ))).comp hf
  have hu : Measurable (fun q => (magnitudeRat (realFloorMagnitude q+1):ℝ)) :=
    (measurable_of_countable (fun n : Nat => (magnitudeRat (n+1):ℝ))).comp hf
  have hp : Measurable (fun q => realFloorMagnitude q%2) :=
    (measurable_of_countable (fun n : Nat => n%2)).comp hf
  exact hf.ite (measurableSet_eq_fun hf measurable_const)
    (hf.ite (measurableSet_lt (measurable_id.sub hl) (hu.sub measurable_id))
      (hs.ite (measurableSet_lt (hu.sub measurable_id) (measurable_id.sub hl))
        (hf.ite (measurableSet_eq_fun hp measurable_const) hs)))

noncomputable def unitInputIndex (q : ℝ) : Nat := realNearestMagnitude (max 0 (min 1 q))
noncomputable def roundUnitReal (q : ℝ) : Bits := pack false (unitInputIndex q)

theorem unitInputIndex_measurable : Measurable unitInputIndex :=
  realNearestMagnitude_measurable.comp (measurable_const.max (measurable_const.min measurable_id))

theorem roundUnitReal_finite (q : ℝ) : exponent (roundUnitReal q)<255 :=
  pack_finite false _ (realNearestMagnitude_le_max _ (le_max_left _ _))

theorem roundUnitReal_value (q : ℝ) :
    (value (roundUnitReal q):ℝ)=(magnitudeRat (unitInputIndex q):ℝ) := by
  have hm : unitInputIndex q≤maxFinite := realNearestMagnitude_le_max _ (le_max_left _ _)
  rw [roundUnitReal,value_pack false _ hm]
  rfl

theorem realFloorMagnitude_rat (q : Rat) : realFloorMagnitude (q:ℝ)=floorMagnitude q := by
  classical
  have hp : (fun m => decide ((magnitudeRat m:ℝ)≤(q:ℝ)))=(fun m => decide (magnitudeRat m≤q)) := by
    funext m
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Rat.cast_le]
  unfold realFloorMagnitude floorMagnitude
  rw [hp]

theorem realNearestMagnitude_rat (q : Rat) : realNearestMagnitude (q:ℝ)=nearestMagnitude q := by
  classical
  unfold realNearestMagnitude
  dsimp only
  rw [realFloorMagnitude_rat]
  unfold nearestMagnitude
  simp only [← Rat.cast_sub,Rat.cast_lt]

theorem roundUnitReal_rat (q : Rat) (hq0 : 0≤q) (hq1 : q≤1) :
    roundUnitReal (q:ℝ)=(roundRat q false).bits := by
  classical
  have h0 : (0:ℝ)≤(q:ℝ) := by exact_mod_cast hq0
  have h1 : (q:ℝ)≤1 := by exact_mod_cast hq1
  have hfinite : |q|<magnitudeRat maxFinite+pow2 103 := by
    rw [abs_of_nonneg hq0]
    have hm : (1:Rat)<magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
    exact hq1.trans_lt hm
  rw [roundRat_bits_of_abs q false hfinite]
  simp only [roundUnitReal,unitInputIndex,min_eq_right h1,max_eq_right h0,
    realNearestMagnitude_rat,abs_of_nonneg hq0]
  have hn : ¬q<0 := by linarith
  simp [hn]

private theorem finite_nonneg_value_magnitude (x : Bits) (hf : exponent x<255) (hx : 0≤value x) :
    (value x:ℝ)=(magnitudeRat (magnitude x):ℝ) := by
  have h := finite_abs_value x hf
  rw [abs_of_nonneg hx] at h
  exact_mod_cast h

theorem roundUnitReal_inputCompatible (a b : Bits) (ha : exponent a<255) (hb : exponent b<255)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
    inputCompatible roundUnitReal a b := by
  intro t ht
  have ht0 : 0≤t := (by exact_mod_cast ha0 : (0:ℝ)≤(value a:ℝ)).trans ht.1
  have ht1 : t≤1 := ht.2.trans (by exact_mod_cast hb1)
  have hindex : unitInputIndex t=realNearestMagnitude t := by
    rw [unitInputIndex,min_eq_right ht1,max_eq_right ht0]
  have hl := realNearestMagnitude_nearest t ht0 (magnitude a) (finite_magnitude_le a ha)
  have hu := realNearestMagnitude_nearest t ht0 (magnitude b) (finite_magnitude_le b hb)
  rw [← finite_nonneg_value_magnitude a ha ha0] at hl
  rw [← finite_nonneg_value_magnitude b hb (ha0.trans hab)] at hu
  have hr : (value a:ℝ)≤(value (roundUnitReal t):ℝ) ∧ (value (roundUnitReal t):ℝ)≤(value b:ℝ) := by
    rw [roundUnitReal_value,hindex]
    exact nearest_preserves_interval _ _ _ _ ht.1 ht.2 hl hu
  exact ⟨roundUnitReal_finite t,by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩

/-- Every decoded response on the countable magnitude index is measurable;
this applies even to complicated finite arithmetic and projected/scaled power. -/
theorem unitInput_response_measurable (response : Nat → ℝ) :
    Measurable (fun t => response (unitInputIndex t)) :=
  (measurable_of_countable response).comp unitInputIndex_measurable

end MtlxSpec.Certified
