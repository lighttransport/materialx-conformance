import MtlxSpec.CheckedReflectionRoundoff
import MtlxSpec.TransmissionGeometryExpr
import MtlxSpec.AlbedoReflectionNative
import MtlxSpec.AlbedoBinary64Scale
import MtlxSpec.AlbedoInstalledBounds
import MtlxSpec.AlbedoInstalledEta
import MtlxSpec.AlbedoGuardedReserve

namespace MtlxSpec.Certified
open Binary32 MtlxSpec.Transport

private def reflectionRaw32Expr : ExprVec3 :=
  ⟨.add (.var 3) (.var 6), .add (.var 4) (.var 7), .add (.var 5) (.var 8)⟩

private def reflectionLength32Expr : Expr :=
  .sqrt (exprDot3 reflectionRaw32Expr reflectionRaw32Expr)

private def reflectionNormalized32Expr : ExprVec3 :=
  let inverse := Expr.divide exprOne reflectionLength32Expr
  ⟨.mul reflectionRaw32Expr.x inverse, .mul reflectionRaw32Expr.y inverse,
    .mul reflectionRaw32Expr.z inverse⟩

private def reflectionNormalDot32Expr : Expr :=
  exprDot3 ⟨.var 0, .var 1, .var 2⟩ reflectionNormalized32Expr

private def reflectionViewDot32Expr : Expr :=
  exprDot3 ⟨.var 3, .var 4, .var 5⟩ reflectionNormalized32Expr

structure ReflectionDirection32 where
  normalDot : Bits
  viewDot : Bits
  normalDotBox : Enclosure
  viewDotBox : Enclosure

/-- SPEC: MaterialX.PBRSpec.md L319-350
The positive-length branch of LightRT's binary32 v3_normalize(wo + wi),
followed by NdotH and VdotH in the order used by eval_reflection_split. -/
def checkReflectionDirection32 (normal view outgoing : BitVec3) : Option ReflectionDirection32 := do
  let env := transmissionInput normal view outgoing oneBits oneBits
  let len ← exactProgramBounds reflectionLength32Expr env
  if 0 < value len.lower then do
    let nh ← exactProgramBounds reflectionNormalDot32Expr env
    let vh ← exactProgramBounds reflectionViewDot32Expr env
    some ⟨reflectionNormalDot32Expr.f32 env, reflectionViewDot32Expr.f32 env, nh, vh⟩
  else none

private theorem reflectionDotReal (normal view outgoing : BitVec3) :
    let env := fun i => (value (transmissionInput normal view outgoing oneBits oneBits i) : ℝ)
    let half := normalizedReal (fun i => view.realVector i + outgoing.realVector i)
    reflectionNormalDot32Expr.real env = dot normal.realVector half ∧
      reflectionViewDot32Expr.real env = dot view.realVector half := by
  simp [reflectionNormalDot32Expr, reflectionViewDot32Expr, reflectionNormalized32Expr,
    reflectionLength32Expr, reflectionRaw32Expr, exprDot3, Expr.real, exprOne_real,
    transmissionInput, vecComponent, BitVec3.realVector, normalizedReal, dot]
  constructor <;> ring

theorem checkReflectionDirection32_sound (normal view outgoing : BitVec3)
    (hn : normal.Finite) (hv : view.Finite) (ho : outgoing.Finite)
    (result : ReflectionDirection32)
    (h : checkReflectionDirection32 normal view outgoing = some result) :
    let env := transmissionInput normal view outgoing oneBits oneBits
    let half := normalizedReal (fun i => view.realVector i + outgoing.realVector i)
    0 < value (reflectionLength32Expr.f32 env) ∧
      exponent result.normalDot < 255 ∧ exponent result.viewDot < 255 ∧
      |(value result.normalDot : ℝ) - dot normal.realVector half| ≤
        (enclosureWidthQ result.normalDotBox : ℝ) ∧
      |(value result.viewDot : ℝ) - dot view.realVector half| ≤
        (enclosureWidthQ result.viewDotBox : ℝ) := by
  unfold checkReflectionDirection32 at h
  obtain ⟨len, hlen, h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  obtain ⟨nh, hnh, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vh, hvh, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hone : exponent oneBits < 255 := by decide
  have hfin := transmissionInput_finite normal view outgoing oneBits oneBits hn hv ho hone hone
  have hl := exactProgramBounds_sound _ _ hfin len hlen
  have hN := exactProgramBounds_sound _ _ hfin nh hnh
  have hV := exactProgramBounds_sound _ _ hfin vh hvh
  have hreal := reflectionDotReal normal view outgoing
  refine ⟨?_, hN.1, hV.1, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (value len.lower : ℝ) := by exact_mod_cast hp
    have H := hpos.trans_le hl.2.2.2.1
    exact_mod_cast H
  · exact enclosure_pair_width _ _ _ hN.2.2 (hreal.1 ▸ hN.2.1)
  · exact enclosure_pair_width _ _ _ hV.2.2 (hreal.2 ▸ hV.2.1)

private def checkReflectionAtScale64 (scaleFor : Rat → Rat) (normal view outgoing : BitVec3)
    (alpha ior tint : Bits) : Option Bits := do
  let prepared ← checkReflectionDirection32 normal view outgoing
  let nv := normal.dotF32 view
  let nl := normal.dotF32 outgoing
  let eta := (div oneBits ior).bits
  let up := AlbedoTableLookup.promotedBitLookup AlbedoTableLookup.installedEntryQ nv alpha eta
  AlbedoTableCert.saturatedDielectricReflection64 alpha prepared.normalDot nv nl prepared.viewDot
    ior tint (scaleFor up)

private theorem checkReflectionAtScale64_finite (scaleFor : Rat → Rat) (normal view outgoing : BitVec3)
    (alpha ior tint bits : Bits)
    (h : checkReflectionAtScale64 scaleFor normal view outgoing alpha ior tint = some bits) :
    exponent bits < 255 := by
  unfold checkReflectionAtScale64 at h
  obtain ⟨prepared, _, h⟩ := bindSome_exists _ _ _ h
  exact AlbedoTableCert.saturatedDielectricReflection64_finite _ _ _ _ _ _ _ _ _ h

/-- SPEC: MaterialX.PBRSpec.md L319-350, L572-590
Compose checked isotropic reflection preparation and the installed lookup
with the current scale and the saturated film-free closure. -/
def checkInstalledReflection64 (normal view outgoing : BitVec3)
    (alpha ior tint : Bits) : Option Bits :=
  checkReflectionAtScale64 AlbedoTableLookup.binary64NativeScale normal view outgoing alpha ior tint

theorem checkInstalledReflection64_finite (normal view outgoing : BitVec3)
    (alpha ior tint bits : Bits)
    (h : checkInstalledReflection64 normal view outgoing alpha ior tint = some bits) :
    exponent bits < 255 :=
  checkReflectionAtScale64_finite _ normal view outgoing alpha ior tint bits h

/-- SPEC: MaterialX.PBRSpec.md L319-350, L572-590
The same checked reflection path with the proposed capped and fallback reserve. -/
def checkGuardedReflection64 (normal view outgoing : BitVec3)
    (alpha ior tint : Bits) : Option Bits :=
  checkReflectionAtScale64 AlbedoTableCert.guardedNativeScale normal view outgoing alpha ior tint

theorem checkGuardedReflection64_finite (normal view outgoing : BitVec3)
    (alpha ior tint bits : Bits)
    (h : checkGuardedReflection64 normal view outgoing alpha ior tint = some bits) :
    exponent bits < 255 :=
  checkReflectionAtScale64_finite _ normal view outgoing alpha ior tint bits h

end MtlxSpec.Certified

namespace MtlxSpec.AlbedoTableLookup
open Binary32

/-- The actual reciprocal IOR belongs to the same accepted eta slab as its
binary32 rounding, on the finite reflection IOR range. -/
theorem installedReflectionEta_selection_actual (ior : Bits)
    (hf : exponent ior < 255) (hi : (1 : Rat)/2 ≤ value ior)
    (p : Nat × Rat)
    (hs : selectEta (value (div oneBits ior).bits) installedEtaHalfwidth installedEtaSlabs = some p) :
    p.1 < 4 ∧ |1/value ior - installedEtaCentre p.1| ≤ installedEtaHalfwidth := by
  have hi0 : 0 < value ior := by linarith
  have hz : isZero ior = false := by
    cases hz : isZero ior
    · rfl
    · have hm : magnitude ior = 0 := by simpa [isZero] using hz
      have hv := finite_abs_value ior hf
      rw [hm, magnitudeRat_zero, abs_of_pos hi0] at hv
      linarith
  have hp : 0 < 1/value ior := div_pos (by norm_num) hi0
  have hq : 1/value ior ≤ 2 := (div_le_iff₀ hi0).2 (by linarith)
  have hlarge : (2 : Rat) < magnitudeRat maxFinite + pow2 103 :=
    by norm_num [magnitudeRat,maxFinite,pow2]
  have hfin : |value oneBits / value ior| < magnitudeRat maxFinite + pow2 103 := by
    rw [oneBits_value, abs_of_pos hp]
    exact hq.trans_lt hlarge
  have h := (div_global_error oneBits ior (by decide) hf hz hfin).2
  rw [oneBits_value, abs_of_pos hp] at h
  have hu : 0 ≤ pow2 (-24) := by unfold pow2; positivity
  have hb := mul_le_mul_of_nonneg_left hq hu
  let rounded := value (div oneBits ior).bits
  have hdist : |1/value ior - rounded| ≤ 2 * pow2 (-24) + pow2 (-150) := by
    rw [abs_sub_comm]
    exact h.trans (by linarith)
  have hr := installedEta_selected_range rounded p hs
  have hsel := installedEta_selection_sound rounded hr.1 hr.2 p hs
  have hc := installedEtaSlabs_centre p (selectEta_sound _ _ _ p hs).1
  have hslack : 2*pow2 (-24) + pow2 (-150) + (1 : Rat)/2^45 ≤ lookupEpsilon :=
    by norm_num [pow2, lookupEpsilon]
  refine ⟨hsel.1, ?_⟩
  rw [← hc]
  calc
    _ ≤ |1/value ior - rounded| + |rounded - p.2| := abs_sub_le _ _ _
    _ ≤ installedEtaHalfwidth := by linarith [hsel.2]

end MtlxSpec.AlbedoTableLookup
