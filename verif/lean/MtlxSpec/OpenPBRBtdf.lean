import MtlxSpec.OpenPBRCoat
import MtlxSpec.OpenPBRTransmission

namespace MtlxSpec.OpenPbr
open Transport MeasureTheory Real
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L284-350. Transmission uses the opposite hemisphere.
The relative index is incident over transmitted, as in the Fresnel function. -/
def transmissionMask (a : ℝ × ℝ) (v : Vec) (hv : 0 < v 2) (eta : ℝ) : Factor :=
  let flip := fun w : Vec => ![w 0, w 1, -w 2]
  mask a v hv (fun q => flip (transmitted eta v (anisotropicCapHalf a.1 a.2 v q.1 q.2))) (by
    have ht : Measurable (fun h => flip (transmitted eta v h)) := by
      apply Measurable.of_eval
      intro i
      fin_cases i <;> dsimp [flip] <;> unfold transmitted snellScale snellRoot dot <;> fun_prop
    exact ht.comp (anisotropicCapHalf_measurable _ _ _))

/-- SPEC: MaterialX.PBRSpec.md L284-350. Unreflected fraction, zero at TIR. -/
def complement (f : Factor) : Factor :=
  ⟨fun q => 1 - f.eval q, measurable_const.sub f.measurable,
   fun q => ⟨sub_nonneg.mpr (f.unit q).2, sub_le_self _ (f.unit q).1⟩⟩

theorem joint_unit (f r t : Factor) (q : ℝ × ℝ) :
    (f.mul r).eval q + ((complement f).mul t).eval q ≤ 1 := by
  change f.eval q * r.eval q + (1-f.eval q) * t.eval q ≤ 1
  linarith [mul_le_of_le_one_right (f.unit q).1 (r.unit q).2,
    mul_le_of_le_one_right (sub_nonneg.mpr (f.unit q).2) (t.unit q).2]

/-- SPEC: MaterialX.PBRSpec.md L2059-2071. T-only microfacet kernel beneath the R layer. -/
def btdf (p : OpenPbrParams) (a : ℝ × ℝ) (v : Vec) (hv : 0 < v 2) :
    EnergyLobe openPbrMeasure :=
  ((complement (dielectric a v p.index p.index_pos)).mul
    (transmissionMask a v hv (1/p.index))).lobe.inr polarMeasure

end
end MtlxSpec.OpenPbr
