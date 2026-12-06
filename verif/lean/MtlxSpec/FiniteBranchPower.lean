import MtlxSpec.NdfGeometryFactor
import MtlxSpec.SharedAllocation

/-! The two actual normal-view power branches are the children of the existing
joint expression. Allocation uses a scaled certified joint budget. Rejection
remains explicit; it is not a single-scattering renderer fallback. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def reflectionCosPowerExpr (alpha eta c : Expr) : Expr :=
  .mul (fresnelPowerExpr eta c)
    (smithMaskExpr alpha (.sub (.mul exprTwo (exprSquare c)) exprOne))
def transmissionCosPowerExpr (alpha eta c : Expr) : Expr :=
  .mul (.sub exprOne (fresnelPowerExpr eta c))
    (.ifLE0 (snellDiscriminantExpr eta c) exprZero
      (smithMaskExpr alpha (normalSnellExpr eta c)))

theorem jointCosPowerExpr_branches (alpha eta c : Expr) :
    jointCosPowerExpr alpha eta c=
      .add (reflectionCosPowerExpr alpha eta c) (transmissionCosPowerExpr alpha eta c) := rfl

def sampledReflectionPowerExpr : Expr := reflectionCosPowerExpr (.var 1) (.var 2) (.var 3)
def sampledTransmissionPowerExpr : Expr := transmissionCosPowerExpr (.var 1) (.var 2) (.var 3)
def branchEnv (alpha eta cosine : Bits) (n : Nat) : Bits :=
  if n=1 then alpha else if n=2 then eta else cosine

def sampledReflectionPowerF32 (alpha eta cosine : Bits) : Bits :=
  sampledReflectionPowerExpr.f32 (branchEnv alpha eta cosine)
def sampledTransmissionPowerF32 (alpha eta cosine : Bits) : Bits :=
  sampledTransmissionPowerExpr.f32 (branchEnv alpha eta cosine)

theorem sampledCosPowerF32_branches (alpha eta cosine : Bits) :
    sampledCosPowerF32 alpha eta cosine=
      (add (sampledReflectionPowerF32 alpha eta cosine)
        (sampledTransmissionPowerF32 alpha eta cosine)).bits := rfl

def allocatedCosPower (factor alpha eta cosine : Bits) : Option SharedAllocation :=
  allocateSharedPower (scaleUnitF32 factor (sampledCosPowerF32 alpha eta cosine))
    (clampUnitF32 (sampledReflectionPowerF32 alpha eta cosine))
    (clampUnitF32 (sampledTransmissionPowerF32 alpha eta cosine))

theorem allocatedCosPower_sound (factor alpha eta cosine : Bits)
    (out : SharedAllocation) (h : allocatedCosPower factor alpha eta cosine=some out) :
    exponent out.reflection<255 ∧ exponent out.transmission<255 ∧
    0≤(value out.reflection:ℝ) ∧ 0≤(value out.transmission:ℝ) ∧
    (value out.reflection:ℝ)+(value out.transmission:ℝ)≤
      (value (scaleUnitF32 factor (sampledCosPowerF32 alpha eta cosine)):ℝ) := by
  have hs := allocateSharedPower_sound _ _ _ out h
  exact ⟨hs.2.1,hs.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2.1⟩

/-- The zero on explicit rejection is a mathematical response, not renderer policy. -/
def allocatedCosPowerResponse (factor alpha eta cosine : Bits) : ℝ :=
  match allocatedCosPower factor alpha eta cosine with
  | none => 0
  | some out => (value out.reflection:ℝ)+(value out.transmission:ℝ)

theorem allocatedCosPowerResponse_le (factor alpha eta cosine : Bits)
    (hf : exponent factor<255) (h0 : 0≤value factor) :
    allocatedCosPowerResponse factor alpha eta cosine≤
      (value (scaleUnitF32 factor (sampledCosPowerF32 alpha eta cosine)):ℝ) := by
  unfold allocatedCosPowerResponse
  split
  next h => exact_mod_cast (scaleUnitF32_range factor _ hf h0).2.1
  next out h => exact (allocatedCosPower_sound factor alpha eta cosine out h).2.2.2.2

theorem geometryFactoryFactor_allocated_word_budget (alpha eta : Bits) (depth : Nat)
    (azimuthWord : Bits) (out : Enclosure)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ word ∈ Finset.range 4294967296, allocatedCosPowerResponse out.lower alpha eta
      (ndf24HalfCosF32 alpha azimuthWord (UInt32.ofNat word)))/(4294967296:ℝ))≤1 := by
  have hf : exponent out.lower<255 ∧ 0≤value out.lower := by
    obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
    have hs := jointFactor_sound upper powerScaleReserve out hf
    exact ⟨hs.2.2.2.2.1.1,by exact_mod_cast hs.2.2.2.1⟩
  apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun word _ =>
    allocatedCosPowerResponse_le out.lower alpha eta _ hf.1 hf.2)) (by norm_num))
  exact geometryFactoryFactor_word_budget alpha eta depth azimuthWord out h

end MtlxSpec.Certified
