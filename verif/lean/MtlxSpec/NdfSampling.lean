import MtlxSpec.StagedNormalInput

/-! The scalar GGX NDF half-cosine schedule from sample_ggx_h. This models its
strict operations before azimuth, vector assembly and normalization. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- Implementation schedule: sqrt((1-u)/(1+(alpha*alpha-1)*u)). -/
def ggxNdfCosExpr (alpha : Bits) : Expr :=
  let one := Expr.lit oneBits
  let a := Expr.lit alpha
  let u := Expr.var 0
  .sqrt (.divide (.sub one u) (.add one (.mul (.sub (.mul a a) one) u)))

def ggxNdfCosF32 (alpha u : Bits) : Bits :=
  (ggxNdfCosExpr alpha).f32 (fun _ => u)

theorem ggxNdfCosExpr_real (alpha : Bits) (t : ℝ) (ht : 0≤t) :
    (ggxNdfCosExpr alpha).real (fun _ => 1-t^2)=normalGgxHalfCos (value alpha) t := by
  simp only [ggxNdfCosExpr,Expr.real,oneBits_value,Rat.cast_one]
  have hn : 1-(1-t^2)=t^2 := by ring
  have hd : 1+((value alpha:ℝ)*(value alpha:ℝ)-1)*(1-t^2)=
      (value alpha:ℝ)^2+(1-(value alpha:ℝ)^2)*t^2 := by ring
  rw [hn,hd,Real.sqrt_div (sq_nonneg t),Real.sqrt_sq ht]
  rfl

theorem ggxNdfCosF32_range (alpha u : Bits) (box out : Enclosure)
    (hu : exponent u<255) (hb : box.Contains (value u:ℝ))
    (hr : (ggxNdfCosExpr alpha).range (fun _ => box)=some out) :
    exponent (ggxNdfCosF32 alpha u)<255 ∧ out.Contains (value (ggxNdfCosF32 alpha u):ℝ) :=
  (ggxNdfCosExpr alpha).range_f32_sound _ _ (fun _ => hu) (fun _ => hb) out hr

theorem ggxNdfCosF32_error (alpha u : Bits) (t : ℝ) (box out : Enclosure)
    (ht : 0≤t) (hu : exponent u<255)
    (hb : box.Contains (value u:ℝ)) (hi : box.Contains (1-t^2))
    (hr : (ggxNdfCosExpr alpha).range (fun _ => box)=some out) :
    |(value (ggxNdfCosF32 alpha u):ℝ)-normalGgxHalfCos (value alpha) t|≤
      (value out.upper:ℝ)-(value out.lower:ℝ) := by
  have hf := (ggxNdfCosF32_range alpha u box out hu hb hr).2
  have hid := (ggxNdfCosExpr alpha).range_sound (fun _ => box) (fun _ => 1-t^2) (fun _ => hi) out hr
  rw [ggxNdfCosExpr_real alpha t ht] at hid
  rw [abs_le]
  constructor <;> linarith [hf.2.1,hf.2.2,hid.2.1,hid.2.2]

/-- Power consumes the sampled half cosine directly, without a CDF round trip. -/
def sampledCosPowerExpr : Expr := jointCosPowerExpr (.var 1) (.var 2) (.var 3)
def sampledCosDensityExpr : Expr := .mul (.mul exprTwo (.var 0)) sampledCosPowerExpr

def sampledCosPowerF32 (alpha eta cosine : Bits) : Bits :=
  sampledCosPowerExpr.f32 (fun n => if n=1 then alpha else if n=2 then eta else cosine)

theorem sampledCosPowerExpr_real (env : Nat → ℝ)
    (hc : env 3=normalGgxHalfCos (env 1) (env 0)) :
    sampledCosPowerExpr.real env=normalGgxJointPower (env 1) (env 2) (env 0) := by
  simp only [sampledCosPowerExpr,jointCosPowerExpr,Expr.real,exprOne_real,exprZero_real,
    exprTwo_real,exprSquare_real,fresnelPowerExpr_real,smithMaskExpr_real,
    snellDiscriminantExpr_real,normalSnellExpr_real,hc,normalGgxJointPower]

noncomputable def ndfUnitPowerResponse (alpha eta : Bits) (t : ℝ) : ℝ :=
  (value (clampUnitF32 (sampledCosPowerF32 alpha eta
    (stagedNormalInput (ggxNdfCosExpr alpha) t))):ℝ)

theorem ndfUnitPowerResponse_range (alpha eta : Bits) (t : ℝ) :
    0≤ndfUnitPowerResponse alpha eta t ∧ ndfUnitPowerResponse alpha eta t≤1 := by
  have h := (clampUnitF32_range (sampledCosPowerF32 alpha eta
    (stagedNormalInput (ggxNdfCosExpr alpha) t))).2
  unfold ndfUnitPowerResponse
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem ndfUnitPowerResponse_measurable (alpha eta : Bits) :
    Measurable (ndfUnitPowerResponse alpha eta) :=
  stagedNormalInput_response_measurable _
    (fun c => (value (clampUnitF32 (sampledCosPowerF32 alpha eta c)):ℝ))

theorem ggxNdfInput_response_measurable (alpha : Bits) (response : Bits → ℝ) :
    Measurable (fun t => response (stagedNormalInput (ggxNdfCosExpr alpha) t)) :=
  stagedNormalInput_response_measurable _ response

end MtlxSpec.Certified
