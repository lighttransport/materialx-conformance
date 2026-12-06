import MtlxSpec.CollapsedSurfacePacket

/-! Exact unit-reference interpretation of canonical normal-incidence rays.
Stored near-unit vectors specify the same oriented line as their real unit
normalization; both axes are precisely the Snell/reflection directions. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000

noncomputable def canonicalUnitAxis (normal : BitVec3) : Transport.Vec :=
  fun i => normal.realVector i / Real.sqrt normal.normSquared

theorem realVector_dot_normSquared (normal : BitVec3) :
    Transport.dot normal.realVector normal.realVector=normal.normSquared := by
  simp [Transport.dot,BitVec3.realVector,BitVec3.normSquared,pow_two]

theorem canonicalUnitAxis_unit (normal : BitVec3) (hn : 0<normal.normSquared) :
    Transport.dot (canonicalUnitAxis normal) (canonicalUnitAxis normal)=1 := by
  calc
    _ = Transport.dot normal.realVector normal.realVector/(Real.sqrt normal.normSquared)^2 := by
      unfold canonicalUnitAxis Transport.dot
      ring
    _ = 1 := by
      rw [realVector_dot_normSquared,Real.sq_sqrt hn.le]
      exact div_self hn.ne'

theorem canonicalUnitAxis_neg (normal : BitVec3) (hf : normal.Finite) :
    canonicalUnitAxis (indexMatchedDirection normal)= -canonicalUnitAxis normal := by
  have hs := indexMatchedDirection_sound normal hf
  funext i
  change (indexMatchedDirection normal).realVector i / Real.sqrt (indexMatchedDirection normal).normSquared=
    -(normal.realVector i / Real.sqrt normal.normSquared)
  rw [hs.2.1,hs.2.2]
  simp only [Pi.neg_apply]
  ring

theorem canonicalUnitAxis_reflection (normal : BitVec3) (hn : 0<normal.normSquared) :
    Transport.reflected (canonicalUnitAxis normal) (canonicalUnitAxis normal)=canonicalUnitAxis normal := by
  have hu := canonicalUnitAxis_unit normal hn
  funext i
  simp [Transport.reflected,hu]
  ring

theorem canonicalUnitAxis_transmission (normal : BitVec3) (eta : ℝ) (hn : 0<normal.normSquared) :
    Transport.transmitted eta (canonicalUnitAxis normal) (canonicalUnitAxis normal)= -canonicalUnitAxis normal := by
  have hu := canonicalUnitAxis_unit normal hn
  funext i
  simp [Transport.transmitted,Transport.snellScale,Transport.snellRoot,hu]
  ring

theorem canonicalUnitAxis_from_band (normal : BitVec3)
    (hn : |normal.normSquared-1|≤1/(1048576:ℝ)) :
    0<normal.normSquared ∧ Transport.dot (canonicalUnitAxis normal) (canonicalUnitAxis normal)=1 := by
  have hb := abs_le.mp hn
  have hp : 0<normal.normSquared := by linarith
  exact ⟨hp,canonicalUnitAxis_unit normal hp⟩

end MtlxSpec.Certified
