import MtlxSpec.BsdfPowerPacket

/-! Checked base-white BSDF/PDF evaluation on prepared decoded geometry scalars.
The full vector reconstruction is checked separately. Each accepted range
contains its real denotation and actual strict binary32 result. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

abbrev TransmissionScalars := Fin 11 → Bits
def transmissionScalarEnv (values : TransmissionScalars) (i : Nat) : Bits := values ⟨i%11,by omega⟩
def transmissionScalarRange (expr : Expr) (values : TransmissionScalars) : Option Enclosure :=
  expr.range (fun i => let x := transmissionScalarEnv values i;⟨x,x⟩)
def transmissionScalarF32 (expr : Expr) (values : TransmissionScalars) : Bits := expr.f32 (transmissionScalarEnv values)
def evalTransmissionPowerExpr : Expr := .divide (.mul evalTransmissionBsdfExpr (.var 3)) evalTransmissionPdfExpr

structure TransmissionScalarEval where
  pdf : Bits
  bsdf : Bits
  power : Bits
  jacobian : Bits
  pdfBox : Enclosure
  bsdfBox : Enclosure
  powerBox : Enclosure
  deriving Repr, DecidableEq

def checkTransmissionScalars (values : TransmissionScalars) : Option TransmissionScalarEval := do
  if (∀ i : Fin 11, exponent (values i)<255) ∧
      0<value (values 0) ∧ value (values 0)≤1 ∧ 0<value (values 1) ∧ values 1≠oneBits ∧
      0<value (values 2) ∧ 0<value (values 3) ∧ 0<value (values 4) ∧ 0<value (values 5) ∧
      value (values 6)<0 ∧ 0<value (values 7) ∧ 0≤value (values 8) ∧ value (values 8)≤1 ∧
      0<value (values 9) ∧ value (values 9)≤1 ∧ 0≤value (values 10) ∧ value (values 10)≤1 then
    let jac ← transmissionScalarRange evalTransmissionJacobianExpr values
    let pdf ← transmissionScalarRange evalTransmissionPdfExpr values
    let bsdf ← transmissionScalarRange evalTransmissionBsdfExpr values
    let power ← transmissionScalarRange evalTransmissionPowerExpr values
    if 0<value jac.lower ∧ 0<value pdf.lower ∧ 0≤value bsdf.lower ∧ 0≤value power.lower then
      some ⟨transmissionScalarF32 evalTransmissionPdfExpr values,
        transmissionScalarF32 evalTransmissionBsdfExpr values,
        transmissionScalarF32 evalTransmissionPowerExpr values,
        transmissionScalarF32 evalTransmissionJacobianExpr values,pdf,bsdf,power⟩
    else none
  else none

theorem transmissionScalarRange_sound (expr : Expr) (values : TransmissionScalars)
    (hf : ∀ i : Fin 11, exponent (values i)<255) (out : Enclosure)
    (h : transmissionScalarRange expr values=some out) :
    out.Contains (expr.real (fun i => (value (transmissionScalarEnv values i):ℝ))) ∧
    exponent (transmissionScalarF32 expr values)<255 ∧
    out.Contains (value (transmissionScalarF32 expr values):ℝ) := by
  have he (i : Nat) : exponent (transmissionScalarEnv values i)<255 := hf ⟨i%11,by omega⟩
  have hi (i : Nat) : (Enclosure.mk (transmissionScalarEnv values i) (transmissionScalarEnv values i)).Contains
      (value (transmissionScalarEnv values i):ℝ) := ⟨⟨he i,he i⟩,le_rfl,le_rfl⟩
  exact ⟨expr.range_sound _ _ hi out h,expr.range_f32_sound _ _ he hi out h⟩

theorem checkTransmissionScalars_sound (values : TransmissionScalars) (out : TransmissionScalarEval)
    (h : checkTransmissionScalars values=some out) :
    exponent out.pdf<255 ∧ exponent out.bsdf<255 ∧ exponent out.power<255 ∧ exponent out.jacobian<255 ∧
    0<(value out.pdf:ℝ) ∧ 0≤(value out.bsdf:ℝ) ∧ 0≤(value out.power:ℝ) ∧ 0<(value out.jacobian:ℝ) ∧
    out.pdfBox.Contains (value out.pdf:ℝ) ∧ out.bsdfBox.Contains (value out.bsdf:ℝ) ∧
    out.powerBox.Contains (value out.power:ℝ) ∧
    out.powerBox.Contains (evalTransmissionPowerExpr.real (fun i => (value (transmissionScalarEnv values i):ℝ))) := by
  unfold checkTransmissionScalars at h
  split_ifs at h with hg
  obtain ⟨jac,hj,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨pdf,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨bsdf,hb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨power,hpow,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hs
  cases Option.some.inj h
  have hj' := transmissionScalarRange_sound _ values hg.1 jac hj
  have hp' := transmissionScalarRange_sound _ values hg.1 pdf hp
  have hb' := transmissionScalarRange_sound _ values hg.1 bsdf hb
  have hw' := transmissionScalarRange_sound _ values hg.1 power hpow
  refine ⟨hp'.2.1,hb'.2.1,hw'.2.1,hj'.2.1,?_,?_,?_,?_,hp'.2.2,hb'.2.2,hw'.2.2,hw'.1⟩
  · exact (by exact_mod_cast hs.2.1 : (0:ℝ)<(value pdf.lower:ℝ)).trans_le hp'.2.2.2.1
  · exact (by exact_mod_cast hs.2.2.1 : (0:ℝ)≤(value bsdf.lower:ℝ)).trans hb'.2.2.2.1
  · exact (by exact_mod_cast hs.2.2.2 : (0:ℝ)≤(value power.lower:ℝ)).trans hw'.2.2.2.1
  · exact (by exact_mod_cast hs.1 : (0:ℝ)<(value jac.lower:ℝ)).trans_le hj'.2.2.2.1

theorem checkTransmissionScalars_jacobian (values : TransmissionScalars) (out : TransmissionScalarEval)
    (h : checkTransmissionScalars values=some out) :
    out.jacobian=transmissionScalarF32 evalTransmissionJacobianExpr values := by
  unfold checkTransmissionScalars at h
  split_ifs at h with hg
  obtain ⟨jac,hj,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨pdf,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨bsdf,hb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨power,hpow,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hs
  cases Option.some.inj h
  rfl

end MtlxSpec.Certified
