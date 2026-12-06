import MtlxSpec.TransmissionIdealTransfer
import MtlxSpec.AnisotropicPowerExpr

/-! Prepared-scalar cell enclosures for anisotropic joint R/T power.
SPEC: MaterialX.PBRSpec.md L319-350
Input-box coverage by a geometric cell is a separate producer obligation.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

abbrev AnisotropicResponseBox := Fin 13 → Enclosure

def responseBoxEnv (box : AnisotropicResponseBox) (i : Nat) : Enclosure :=
  box ⟨i%13,Nat.mod_lt _ (by norm_num)⟩

def anisotropicJointResponseExpr : Expr := .add anisotropicReflectionPowerExpr anisotropicTransmissionPowerExpr

structure AnisotropicResponseCellCertificate where
  reflection : Enclosure
  transmission : Enclosure
  joint : Enclosure

def certifyAnisotropicResponseCell (box : AnisotropicResponseBox) : Option AnisotropicResponseCellCertificate := do
  if 0<value (box 0).lower ∧ value (box 0).upper ≤ 1 ∧
      0<value (box 1).lower ∧ value (box 1).upper ≤ 1 ∧
      0<value (box 2).lower ∧ (value (box 2).upper<1 ∨ 1<value (box 2).lower) ∧
      0 ≤ value (box 3).lower ∧ value (box 3).upper ≤ 1 ∧ 0<value (box 6).lower then do
    let r ← anisotropicReflectionPowerExpr.range (responseBoxEnv box)
    let t ← anisotropicTransmissionPowerExpr.range (responseBoxEnv box)
    let joint ← rangeAdd r t
    some ⟨r,t,joint⟩
  else none

theorem certifyAnisotropicResponseCell_sources (box : AnisotropicResponseBox)
    (out : AnisotropicResponseCellCertificate) (h : certifyAnisotropicResponseCell box=some out) :
    anisotropicReflectionPowerExpr.range (responseBoxEnv box)=some out.reflection ∧
    anisotropicTransmissionPowerExpr.range (responseBoxEnv box)=some out.transmission ∧
    anisotropicJointResponseExpr.range (responseBoxEnv box)=some out.joint := by
  unfold certifyAnisotropicResponseCell at h
  split_ifs at h with hp
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨j,hj,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  refine ⟨hr,ht,?_⟩
  simp only [anisotropicJointResponseExpr,Expr.range,hr,ht]
  exact hj

theorem anisotropicResponseCell_real (box : AnisotropicResponseBox)
    (out : AnisotropicResponseCellCertificate) (h : certifyAnisotropicResponseCell box=some out)
    (env : Nat → ℝ) (henv : ∀ i, (responseBoxEnv box i).Contains (env i)) :
    out.reflection.Contains (anisotropicReflectionPowerExpr.real env) ∧
    out.transmission.Contains (anisotropicTransmissionPowerExpr.real env) ∧
    out.joint.Contains (anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env) := by
  have hs := certifyAnisotropicResponseCell_sources box out h
  exact ⟨Expr.range_sound _ _ env henv _ hs.1,Expr.range_sound _ _ env henv _ hs.2.1,
    by simpa [anisotropicJointResponseExpr,Expr.real] using Expr.range_sound _ _ env henv _ hs.2.2⟩

theorem anisotropicResponseCell_f32 (box : AnisotropicResponseBox)
    (out : AnisotropicResponseCellCertificate) (h : certifyAnisotropicResponseCell box=some out)
    (env : Nat → Bits) (hf : ∀ i, exponent (env i)<255)
    (henv : ∀ i, (responseBoxEnv box i).Contains (value (env i):ℝ)) :
    exponent (anisotropicReflectionPowerExpr.f32 env)<255 ∧
    exponent (anisotropicTransmissionPowerExpr.f32 env)<255 ∧
    exponent (anisotropicJointResponseExpr.f32 env)<255 ∧
    out.reflection.Contains (value (anisotropicReflectionPowerExpr.f32 env):ℝ) ∧
    out.transmission.Contains (value (anisotropicTransmissionPowerExpr.f32 env):ℝ) ∧
    out.joint.Contains (value (anisotropicJointResponseExpr.f32 env):ℝ) := by
  have hs := certifyAnisotropicResponseCell_sources box out h
  have hr := Expr.range_f32_sound _ _ env hf henv _ hs.1
  have ht := Expr.range_f32_sound _ _ env hf henv _ hs.2.1
  have hj := Expr.range_f32_sound _ _ env hf henv _ hs.2.2
  exact ⟨hr.1,ht.1,hj.1,hr.2,ht.2,hj.2⟩

def responseCellRealUpperQ (out : AnisotropicResponseCellCertificate) : Rat := min (value out.joint.upper) 1

theorem anisotropicResponseCell_real_unit (box : AnisotropicResponseBox)
    (out : AnisotropicResponseCellCertificate) (h : certifyAnisotropicResponseCell box=some out)
    (env : Nat → ℝ) (henv : ∀ i, (responseBoxEnv box i).Contains (env i)) :
    0 ≤ anisotropicReflectionPowerExpr.real env ∧ 0 ≤ anisotropicTransmissionPowerExpr.real env ∧
    anisotropicReflectionPowerExpr.real env+anisotropicTransmissionPowerExpr.real env ≤
      (responseCellRealUpperQ out:ℝ) := by
  have hs := anisotropicResponseCell_real box out h env henv
  have hc := h
  unfold certifyAnisotropicResponseCell at hc
  split_ifs at hc with hp
  have he : 0 ≤ env 2 := by
    have hl : (0:ℝ)<(value (box 2).lower:ℝ) := by exact_mod_cast hp.2.2.2.2.1
    have hh := (henv 2).2.1
    change (value (box 2).lower:ℝ) ≤ env 2 at hh
    linarith
  have hcos : 0 ≤ env 3 := by
    have hl : (0:ℝ) ≤ (value (box 3).lower:ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.1
    have hh := (henv 3).2.1
    change (value (box 3).lower:ℝ) ≤ env 3 at hh
    exact hl.trans hh
  have hv : 0<env 6 := by
    have hl : (0:ℝ)<(value (box 6).lower:ℝ) := by exact_mod_cast hp.2.2.2.2.2.2.2.2
    have hh := (henv 6).2.1
    change (value (box 6).lower:ℝ) ≤ env 6 at hh
    exact hl.trans_le hh
  have hb := anisotropicPowerExpr_real_budget env he hcos hv
  refine ⟨hb.1,hb.2.1,?_⟩
  simp only [responseCellRealUpperQ,Rat.cast_min,Rat.cast_one]
  exact le_min hs.2.2.2.2 hb.2.2

end MtlxSpec.Certified
