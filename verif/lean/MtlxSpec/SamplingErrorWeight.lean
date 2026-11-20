import MtlxSpec.SamplingBadSet
import MtlxSpec.IdealHalfCell
import MtlxSpec.HalfCellResponse

/-
# Error-weighted sampling-path leaf certificate

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

The bad-set term in `weighted_albedo_error` is the integral of an error bound `M`, not the bare
measure of the bad set.  On the good set the proved pointwise bound gives `|f̂ - f| ≤ ρ f`;
off it both the exact and float sample weights lie in `[0, 1+u]`, giving `|f̂ - f| ≤ (1+u) f`.
This module encloses the error-weighted integrand `c(p) · (fR + fT)` with `c = ρ` on good cells
and `c = 1+u` otherwise, using `certifyIdealVndfResponseCell` for the lobe-power enclosure.
Because the lobe power vanishes at grazing directions, this is far tighter than the
unweighted `[0,1]` fallback of `SamplingBadSet`.
-/
namespace MtlxSpec.Certified

open Binary32 Real MtlxSpec.Transport MeasureTheory Set
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The proved relative-error constant used in the budget (α ≥ 0.15, sampling path). -/
abbrev samplingRho : Rat := 106 / 100000

/-- Binary32 unit roundoff. -/
abbrev samplingU : Rat := 1 / 16777216

/-- The good-set minimum transmitted cosine. -/
abbrev samplingNlMin : Rat := 1 / 16

/-- A cell is good only if all three direction conditions hold throughout its enclosure. -/
def samplingGoodClass (eOh eNlR eNlT : Enclosure) : SamplingOhClass :=
  if value eOh.upper < (1 / 2 : Rat) then .bad
  else if (1 / 2 : Rat) ≤ value eOh.lower ∧
      (1 / 16 : Rat) ≤ value eNlR.lower ∧ (1 / 16 : Rat) ≤ value eNlT.lower then .good
  else .unknown

theorem samplingGoodClass_bad (eOh eNlR eNlT : Enclosure)
    (h : samplingGoodClass eOh eNlR eNlT = .bad) : value eOh.upper < (1 / 2 : Rat) := by
  unfold samplingGoodClass at h
  split_ifs at h <;> norm_num at * <;> simp_all

theorem samplingGoodClass_good (eOh eNlR eNlT : Enclosure)
    (h : samplingGoodClass eOh eNlR eNlT = .good) :
    (1 / 2 : Rat) ≤ value eOh.lower ∧ (1 / 16 : Rat) ≤ value eNlR.lower ∧
      (1 / 16 : Rat) ≤ value eNlT.lower := by
  unfold samplingGoodClass at h
  split_ifs at h <;> norm_num at * <;> simp_all

structure SamplingErrorBoxCertificate where
  response : IdealVndfResponseCellCertificate
  oh : Enclosure
  nlR : Enclosure
  nlT : Enclosure
  cls : SamplingOhClass

/-- Certify the error-weight class and the lobe-power enclosure of a UV rectangle. -/
def certifySamplingErrorBox (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat) :
    Option SamplingErrorBoxCertificate := do
  let resp ← certifyIdealVndfResponseCell ax ay eta view a b c d
  let oh := resp.response.geometry.reflection.incidence
  let nlr := resp.response.geometry.reflection.z
  let nlt ← rangeNeg resp.response.geometry.z
  some ⟨resp, oh, nlr, nlt, samplingGoodClass oh nlr nlt⟩

/-- The incidence and outgoing-cosine enclosures are sound, and the class agrees with them. -/
theorem certifySamplingErrorBox_sound (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : SamplingErrorBoxCertificate)
    (h : certifySamplingErrorBox ax ay eta view a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    let half := anisotropicCapHalf (value ax) (value ay) view.realVector u v
    (out.response.response.response.joint).Contains (idealVndfCellPower ax ay eta view u v) ∧
    out.oh.Contains (dot view.realVector half) ∧
    out.nlR.Contains (reflected view.realVector half 2) ∧
    out.nlT.Contains (-(normalizedReal (transmitted (value eta) view.realVector half) 2)) := by
  unfold certifySamplingErrorBox at h
  obtain ⟨resp, hresp, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨nlt, hnlt, h⟩ := bindSome_exists _ _ _ h
  let respJoint := resp.response.response.joint
  let respOh := resp.response.geometry.reflection.incidence
  let respNlR := resp.response.geometry.reflection.z
  cases Option.some.inj h
  dsimp only
  let half := anisotropicCapHalf (value ax) (value ay) view.realVector u v
  -- unpack the response certificate
  unfold certifyIdealVndfResponseCell at hresp
  obtain ⟨hcell, hhcell, hresp⟩ := bindSome_exists _ _ _ hresp
  obtain ⟨response, hresponse, hresp⟩ := bindSome_exists _ _ _ hresp
  cases Option.some.inj hresp
  -- lobe-power enclosure
  have hjoint : respJoint.Contains
      (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv
        (halfCellIdealScalars ax ay eta view half)) +
       anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv
        (halfCellIdealScalars ax ay eta view half))) :=
    halfResponseCell_real _ view ax ay eta response hresponse half
      (certifyIdealVndfHalfCell_sound ax ay view a b c d hcell hhcell u v hu hv)
  -- half-vector enclosure
  have hhalf := certifyIdealVndfHalfCell_sound ax ay view a b c d hcell hhcell u v hu hv
  -- unpack the half-response certificate
  unfold certifyHalfResponseCell at hresponse
  split_ifs at hresponse with hf
  obtain ⟨g, hg, hresponse⟩ := bindSome_exists _ _ _ hresponse
  obtain ⟨nz, hnz, hresponse⟩ := bindSome_exists _ _ _ hresponse
  obtain ⟨r, hr, hresponse⟩ := bindSome_exists _ _ _ hresponse
  cases Option.some.inj hresponse
  have hgs := certifyHalfTransmissionCell_sources (idealHalfCellBox hcell.half) view eta g hg
  have hgrs := certifyHalfReflectionCell_sources (idealHalfCellBox hcell.half) view g.reflection hgs.2.1
  have href := halfReflectionCell_real (idealHalfCellBox hcell.half) view g.reflection hgs.2.1 half hhalf
  have htrans := halfTransmissionCell_real (idealHalfCellBox hcell.half) view eta g hg half hhalf
  have hneg := rangeNeg_sound g.z nlt (normalizedReal (transmitted (value eta) view.realVector half) 2) htrans.2.2 hnlt
  constructor
  · simpa only [idealVndfCellPower] using hjoint
  constructor
  · exact by simpa only [respOh] using href.1
  constructor
  · exact by simpa only [respNlR] using href.2.2.2
  · exact hneg


/-- Coefficient of the error-weighted integrand: `ρ` on proved-good cells, `1+u` otherwise. -/
def samplingWeightCoef (rho : Rat) (cls : SamplingOhClass) : Rat :=
  match cls with
  | .good => rho
  | _ => 1 + samplingU

theorem samplingWeightCoef_nonneg (rho : Rat) (hrho : 0 ≤ rho) (cls : SamplingOhClass) :
    0 ≤ samplingWeightCoef rho cls := by
  cases cls <;> simp [samplingWeightCoef] <;> positivity

theorem samplingWeightCoef_le (rho : Rat) (hrho_le : rho ≤ 1 + samplingU) (cls : SamplingOhClass) :
    samplingWeightCoef rho cls ≤ 1 + samplingU := by
  cases cls <;> simp [samplingWeightCoef]
  · simpa [samplingU] using hrho_le

end MtlxSpec.Certified
