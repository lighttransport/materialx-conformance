import MtlxSpec.TransmissionEvalExpr

/-! A paired BSDF/PDF construction whose exact converted power and actual rounded
throughput are checked against a supplied proved event budget. A small endpoint
retreat aids acceptance; safety depends on the final enclosure, not the retreat. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def packetScaleExpr (radiance : Bool) : Expr := if radiance then exprSquare (.var 3) else exprOne
/-- Variables: budget or BSDF, PDF, outgoing cosine, eta. -/
def packetCandidateExpr (radiance : Bool) : Expr :=
  .divide (.mul (.mul (.var 0) (.var 1)) (packetScaleExpr radiance)) (.var 2)
def packetPowerExpr (radiance : Bool) : Expr :=
  .divide (.divide (.mul (.var 0) (.var 2)) (.var 1)) (packetScaleExpr radiance)
def packetEnv (first pdf cosine eta : Bits) (i : Nat) : Bits :=
  if i=0 then first else if i=1 then pdf else if i=2 then cosine else eta

def packetRetreat (x : Bits) : Bits := UInt32.ofNat (magnitude x-8)
structure BsdfPowerPacket where
  bsdf : Bits
  power : Bits

def makeBsdfPowerPacket (budget pdf cosine eta : Bits) (radiance : Bool) : Option BsdfPowerPacket := do
  if exponent budget<255 ∧ exponent pdf<255 ∧ exponent cosine<255 ∧ exponent eta<255 ∧
      0≤value budget ∧ 0<value pdf ∧ 0<value cosine ∧ 0<value eta then
    let env := packetEnv budget pdf cosine eta
    let candidate ← (packetCandidateExpr radiance).range (fun i => ⟨env i,env i⟩)
    if 0≤value candidate.lower then
      let bsdf := packetRetreat candidate.lower
      let _ ← rangePoint bsdf
      let finalEnv := packetEnv bsdf pdf cosine eta
      let powerBox ← (packetPowerExpr radiance).range (fun i => ⟨finalEnv i,finalEnv i⟩)
      if 0≤value bsdf ∧ 0≤value powerBox.lower ∧ value powerBox.upper≤value budget then
        some ⟨bsdf,(packetPowerExpr radiance).f32 finalEnv⟩
      else none
    else none
  else none

theorem packetPowerExpr_real (radiance : Bool) (env : Nat → ℝ) :
    (packetPowerExpr radiance).real env=(env 0*env 2/env 1)/(if radiance then (env 3)^2 else 1) := by
  cases radiance <;> simp [packetPowerExpr,packetScaleExpr,Expr.real,pow_two]

theorem makeBsdfPowerPacket_sound (budget pdf cosine eta : Bits) (radiance : Bool)
    (out : BsdfPowerPacket) (h : makeBsdfPowerPacket budget pdf cosine eta radiance=some out) :
    exponent out.bsdf<255 ∧ exponent out.power<255 ∧ 0≤(value out.bsdf:ℝ) ∧
    0≤(value out.power:ℝ) ∧ (value out.power:ℝ)≤(value budget:ℝ) ∧
    ((value out.bsdf:ℝ)*(value cosine:ℝ)/(value pdf:ℝ))/(if radiance then (value eta:ℝ)^2 else 1)≤(value budget:ℝ) := by
  unfold makeBsdfPowerPacket at h
  split_ifs at h with hg
  obtain ⟨candidate,hc,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hnonneg
  obtain ⟨bsdfBox,hb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨powerBox,hp,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hbudget
  cases Option.some.inj h
  let bsdf := packetRetreat candidate.lower
  let env := packetEnv bsdf pdf cosine eta
  have hf (i : Nat) : exponent (env i)<255 := by
    dsimp [env,packetEnv]
    split_ifs
    · exact (rangePoint_sound _ _ hb).1
    · exact hg.2.1
    · exact hg.2.2.1
    · exact hg.2.2.2.1
  have hi (i : Nat) : (Enclosure.mk (env i) (env i)).Contains (value (env i):ℝ) :=
    ⟨⟨hf i,hf i⟩,le_rfl,le_rfl⟩
  have hfloat := (packetPowerExpr radiance).range_f32_sound _ env hf hi powerBox hp
  have hreal := (packetPowerExpr radiance).range_sound _ (fun i => (value (env i):ℝ)) hi powerBox hp
  have hl : (0:ℝ)≤(value powerBox.lower:ℝ) := by exact_mod_cast hbudget.2.1
  have hu : (value powerBox.upper:ℝ)≤(value budget:ℝ) := by exact_mod_cast hbudget.2.2
  refine ⟨(rangePoint_sound _ _ hb).1,hfloat.1,by exact_mod_cast hbudget.1,
    hl.trans hfloat.2.2.1,hfloat.2.2.2.trans hu,?_⟩
  have hh := hreal.2.2.trans hu
  simpa [packetPowerExpr_real,env,packetEnv] using hh

theorem makeBsdfPowerPacket_input_positive (budget pdf cosine eta : Bits) (radiance : Bool)
    (out : BsdfPowerPacket) (h : makeBsdfPowerPacket budget pdf cosine eta radiance=some out) :
    0<(value pdf:ℝ) ∧ 0<(value cosine:ℝ) ∧ 0<(value eta:ℝ) := by
  unfold makeBsdfPowerPacket at h
  split_ifs at h with hg
  exact ⟨by exact_mod_cast hg.2.2.2.2.2.1,by exact_mod_cast hg.2.2.2.2.2.2.1,
    by exact_mod_cast hg.2.2.2.2.2.2.2⟩

theorem makeBsdfPowerPacket_converted_nonnegative (budget pdf cosine eta : Bits) (radiance : Bool)
    (out : BsdfPowerPacket) (h : makeBsdfPowerPacket budget pdf cosine eta radiance=some out) :
    0≤((value out.bsdf:ℝ)*(value cosine:ℝ)/(value pdf:ℝ))/
      (if radiance then (value eta:ℝ)^2 else 1) := by
  have hi := makeBsdfPowerPacket_input_positive budget pdf cosine eta radiance out h
  have hb := (makeBsdfPowerPacket_sound budget pdf cosine eta radiance out h).2.2.1
  apply div_nonneg (div_nonneg (mul_nonneg hb hi.2.1.le) hi.1.le)
  cases radiance <;> simp [sq_nonneg]

end MtlxSpec.Certified
