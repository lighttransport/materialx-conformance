import MtlxSpec.VndfPartition
import MtlxSpec.IdealHalfResponse

/-! Closed-domain ideal VNDF passivity for sound rejected-cell area reserves.
SPEC: MaterialX.PBRSpec.md L319-350
This is a real response bound, not a finite numerical reserve or a tight albedo
certificate. In particular, a unit fallback alone cannot meet the width target.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem anisotropicCapHalf_incidence_nonneg_closed (ax ay : ℝ) (view : Vec) (hv : 0<view 2)
    (u v : ℝ) (hv0 : 0≤v) (hv1 : v≤1) :
    0≤dot view (anisotropicCapHalf ax ay view u v) := by
  let x := anisoAxes ax ay view
  let s := normalizedReal x
  let cap := capSample s u v
  have hs : dot s s=1 := stretchedView_unit ax ay view hv
  have hsz : 0<s 2 := stretchedView_z_pos ax ay view hv
  have hsz1 : s 2≤1 := view_z_le_one s hs
  have hz : -1≤capZ (s 2) v ∧ capZ (s 2) v≤1 := by
    rw [capZ_eq]
    constructor <;> nlinarith
  have hc : dot cap cap=1 := capPoint_unit _ _ hz.1 hz.2
  have hrawz : 0≤capRaw s cap 2 := by
    change 0≤capZ (s 2) v+s 2
    rw [capZ_eq]
    nlinarith
  have heq : anisotropicCapRaw ax ay view u v=anisoAxes ax ay (capRaw s cap) := by
    funext k
    fin_cases k
    · rfl
    · rfl
    · exact max_eq_left hrawz
  have hn := capRaw_norm s cap hs hc
  have hnon : 0≤dot (capRaw s cap) (capRaw s cap) := by
    unfold dot
    nlinarith [sq_nonneg (capRaw s cap 0),sq_nonneg (capRaw s cap 1),sq_nonneg (capRaw s cap 2)]
  have hdot : dot s (capRaw s cap)=1+dot s cap := by
    have he : dot s (capRaw s cap)=dot s cap+dot s s := by unfold dot capRaw;ring
    rw [he,hs]
    ring
  have hsnon : 0≤dot s (capRaw s cap) := by rw [hdot];linarith
  have hlen : 0<sqrt (dot x x) := Real.sqrt_pos.mpr (dot_self_pos_of_z x (by simpa [x,anisoAxes] using hv))
  have hxnon : 0≤dot x (capRaw s cap) := by
    rw [show s=normalizedReal x from rfl,dot_normalizedReal_left] at hsnon
    have hm := mul_nonneg hsnon hlen.le
    rwa [div_mul_cancel₀ _ hlen.ne'] at hm
  unfold anisotropicCapHalf
  rw [dot_normalizedReal_right,heq,anisoAxes_adjoint]
  exact div_nonneg hxnon (Real.sqrt_nonneg _)

theorem idealVndfCellPower_unit_closed (ax ay eta : Bits) (view : BitVec3)
    (he : 0≤value eta) (hv : 0<value view.z) (u v : ℝ) (hv0 : 0≤v) (hv1 : v≤1) :
    0 ≤ idealVndfCellPower ax ay eta view u v ∧ idealVndfCellPower ax ay eta view u v≤1 := by
  have hinc := anisotropicCapHalf_incidence_nonneg_closed (value ax) (value ay) view.realVector
    (by change (0:ℝ)<(value view.z:ℝ); exact_mod_cast hv) u v hv0 hv1
  have hb := anisotropicPowerExpr_real_budget
    (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v)))
    (by change (0:ℝ)≤(value eta:ℝ); exact_mod_cast he) hinc
    (by change (0:ℝ)<(value view.z:ℝ); exact_mod_cast hv)
  exact ⟨add_nonneg hb.1 hb.2.1,hb.2.2⟩

def idealVndfUnitLeafRange (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) : Option IntegralBounds :=
  if 0≤value eta ∧ 0<value view.z ∧ 0≤a ∧ a≤b ∧ b≤1 ∧ 0≤c ∧ c≤d ∧ d≤1 then
    match idealHalfResponseLeafRange ax ay eta view a b c d with
    | some r => some ⟨max 0 r.lower,min 1 r.upper⟩
    | none => some ⟨0,1⟩
  else none

theorem idealVndfUnitLeafRange_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : IntegralBounds) (h : idealVndfUnitLeafRange ax ay eta view a b c d=some out) :
    RectangleRangeContains (fun p => idealVndfCellPower ax ay eta view p.1 p.2) a b c d out := by
  unfold idealVndfUnitLeafRange at h
  split_ifs at h with hp
  obtain ⟨heta,hview,ha,hab,hb,hc,hcd,hd⟩ := hp
  intro u hu v hv
  have hv0 : 0≤v := (by exact_mod_cast hc : (0:ℝ)≤c).trans hv.1
  have hv1 : v≤1 := hv.2.trans (by exact_mod_cast hd : (d:ℝ)≤1)
  have hunit := idealVndfCellPower_unit_closed ax ay eta view heta hview u v hv0 hv1
  cases hr : idealHalfResponseLeafRange ax ay eta view a b c d with
  | none =>
    simp only [hr] at h
    cases Option.some.inj h
    simpa only [IntegralBounds.Contains,Rat.cast_zero,Rat.cast_one] using hunit
  | some r =>
    simp only [hr] at h
    cases Option.some.inj h
    have hb := idealHalfResponseLeafRange_sound ax ay eta view a b c d r hr u hu v hv
    simpa only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one] using
      And.intro (max_le hunit.1 hb.1) (le_min hunit.2 hb.2)

def certifyIdealVndfUnitPartition (ax ay eta : Bits) (view : BitVec3) (tree : UvPartition)
    (a b c d : Rat) : Option UvPartitionBounds :=
  checkUvPartition (idealVndfUnitLeafRange ax ay eta view) tree a b c d

theorem certifyIdealVndfUnitPartition_sound (ax ay eta : Bits) (view : BitVec3) (tree : UvPartition)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : certifyIdealVndfUnitPartition ax ay eta view tree a b c d=some out) :
    out.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) :=
  (checkUvPartition_sound _ _ (idealVndfCellPower_measurable ax ay eta view)
    (idealVndfUnitLeafRange_sound ax ay eta view) tree a b c d out h).2.2.2

end MtlxSpec.Certified
