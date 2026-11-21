import MtlxSpec.SamplingBadSet
import MtlxSpec.IdealHalfCell
import MtlxSpec.HalfCellResponse
import MtlxSpec.VndfUnitFallback
import MtlxSpec.LobeErrorG
import MtlxSpec.LobeErrorK
import MtlxSpec.LobeErrorHalf
import MtlxSpec.LobeErrorBridge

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

/-- Binary32 unit roundoff as a real (avoids Rat/ℝ normalization mismatches). -/
noncomputable abbrev uR : ℝ := (16777216 : ℝ)⁻¹

theorem samplingU_cast : ((samplingU : Rat) : ℝ) = uR := by
  norm_num [samplingU, uR]

theorem samplingCoef_cast (rho : Rat) (cls : SamplingOhClass) :
    (samplingWeightCoef rho cls : ℝ) =
      (if cls = .good then (rho : ℝ) else 1 + uR) := by
  cases cls <;> simp [samplingWeightCoef] <;> norm_num [samplingU, uR]

/-- The good-set predicate in the real domain. -/
def samplingRealGood (ax ay eta : Bits) (view : BitVec3) (p : ℝ × ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ dot view.realVector
      (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) ∧
  (1 / 16 : ℝ) ≤ reflected view.realVector
      (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) 2 ∧
  (1 / 16 : ℝ) ≤ -(normalizedReal (transmitted (value eta) view.realVector
      (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2)) 2)

/-- The error-weighted integrand: `ρ·f` on the good set, `(1+u)·f` off it. -/
noncomputable def samplingErrorIntegrand (ax ay eta : Bits) (view : BitVec3) (rho : Rat)
    (p : ℝ × ℝ) : ℝ := by
  classical
  exact (if samplingRealGood ax ay eta view p then (rho : ℝ) else 1 + uR) *
    idealVndfCellPower ax ay eta view p.1 p.2

/-- Leaf bound for the error-weighted integrand.  `checkUvPartition` applies the area.
    Out-of-range rectangles return `none` so `checkUvPartition_sound` is applicable. -/
def samplingErrorLeaf (ax ay eta : Bits) (view : BitVec3) (rho : Rat)
    (a b c d : Rat) : Option IntegralBounds :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
    match certifySamplingErrorBox ax ay eta view a b c d with
    | none => some ⟨0, 1 + samplingU⟩
    | some out => some ⟨0, samplingWeightCoef rho out.cls * min 1 (value out.response.response.response.joint.upper)⟩
  else none

theorem samplingErrorIntegrand_nonneg (ax ay eta : Bits) (view : BitVec3) (rho : Rat)
    (hrho : 0 ≤ rho) (heta : 0 ≤ value eta) (hv : 0 < value view.z)
    (u v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ samplingErrorIntegrand ax ay eta view rho (u, v) := by
  classical
  have hpow := (idealVndfCellPower_unit_closed ax ay eta view heta hv u v hv0 hv1).1
  by_cases hg : samplingRealGood ax ay eta view (u, v)
  · simp [samplingErrorIntegrand, hg]
    exact mul_nonneg (by exact_mod_cast hrho) hpow
  · simp [samplingErrorIntegrand, hg]
    exact mul_nonneg (by positivity) hpow

theorem samplingIntegrand_le_of_good (ax ay eta : Bits) (view : BitVec3) (rho : Rat)
    (u v coef jup : ℝ) (hg : samplingRealGood ax ay eta view (u, v))
    (hcoef : (rho : ℝ) ≤ coef) (hcoef0 : 0 ≤ coef)
    (heta : 0 ≤ value eta) (hv : 0 < value view.z) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hpowle : idealVndfCellPower ax ay eta view u v ≤ jup) :
    samplingErrorIntegrand ax ay eta view rho (u, v) ≤ coef * jup := by
  classical
  have hpow0 := (idealVndfCellPower_unit_closed ax ay eta view heta hv u v hv0 hv1).1
  simp [samplingErrorIntegrand, hg]
  calc
    (rho : ℝ) * idealVndfCellPower ax ay eta view u v ≤
        coef * idealVndfCellPower ax ay eta view u v :=
      mul_le_mul_of_nonneg_right hcoef hpow0
    _ ≤ coef * jup := mul_le_mul_of_nonneg_left hpowle hcoef0

theorem samplingIntegrand_le_of_not_good (ax ay eta : Bits) (view : BitVec3) (rho : Rat)
    (u v coef jup : ℝ) (hg : ¬ samplingRealGood ax ay eta view (u, v))
    (hcoef : 1 + uR ≤ coef) (hcoef0 : 0 ≤ coef)
    (heta : 0 ≤ value eta) (hv : 0 < value view.z) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hpowle : idealVndfCellPower ax ay eta view u v ≤ jup) :
    samplingErrorIntegrand ax ay eta view rho (u, v) ≤ coef * jup := by
  classical
  have hpow0 := (idealVndfCellPower_unit_closed ax ay eta view heta hv u v hv0 hv1).1
  simp [samplingErrorIntegrand, hg]
  calc
    (1 + uR) * idealVndfCellPower ax ay eta view u v ≤
        coef * idealVndfCellPower ax ay eta view u v :=
      mul_le_mul_of_nonneg_right hcoef hpow0
    _ ≤ coef * jup := mul_le_mul_of_nonneg_left hpowle hcoef0

theorem certifySamplingErrorBox_cls (ax ay eta : Bits) (view : BitVec3) (a b c d : Rat)
    (out : SamplingErrorBoxCertificate)
    (h : certifySamplingErrorBox ax ay eta view a b c d = some out) :
    out.cls = samplingGoodClass out.oh out.nlR out.nlT := by
  unfold certifySamplingErrorBox at h
  obtain ⟨resp, hresp, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨nlt, hnlt, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  rfl

theorem samplingErrorLeaf_sound (ax ay eta : Bits) (view : BitVec3) (rho : Rat)
    (heta : 0 ≤ value eta) (hv : 0 < value view.z) (hrho : 0 ≤ rho)
    (hrho_le : rho ≤ 1 + samplingU)
    (a b c d : Rat) (r : IntegralBounds)
    (h : samplingErrorLeaf ax ay eta view rho a b c d = some r) :
    RectangleRangeContains (samplingErrorIntegrand ax ay eta view rho) a b c d r := by
  classical
  unfold samplingErrorLeaf at h
  split_ifs at h with hrange
  · obtain ⟨ha0, hab, hb1, hc0, hcd, hd1⟩ := hrange
    cases hcert : certifySamplingErrorBox ax ay eta view a b c d with
    | none =>
        simp [hcert] at h
        subst r
        intro u hu v hv'
        have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hc0) hv'.1
        have hv1 : v ≤ 1 := hv'.2.trans (by exact_mod_cast hd1)
        have hpow := idealVndfCellPower_unit_closed ax ay eta view heta hv u v hv0 hv1
        have hnon := samplingErrorIntegrand_nonneg ax ay eta view rho hrho heta hv u v hv0 hv1
        have hle : samplingErrorIntegrand ax ay eta view rho (u, v) ≤ 1 + uR := by
          by_cases hg : samplingRealGood ax ay eta view (u, v)
          · calc
              samplingErrorIntegrand ax ay eta view rho (u, v) ≤ (1 + uR) * 1 :=
                samplingIntegrand_le_of_good ax ay eta view rho u v (1 + uR) 1 hg
                  (by rw [← samplingU_cast]; exact_mod_cast hrho_le) (by positivity) heta hv hv0 hv1 hpow.2
              _ = 1 + uR := by ring
          · calc
              samplingErrorIntegrand ax ay eta view rho (u, v) ≤ (1 + uR) * 1 :=
                samplingIntegrand_le_of_not_good ax ay eta view rho u v (1 + uR) 1 hg
                  le_rfl (by positivity) heta hv hv0 hv1 hpow.2
              _ = 1 + uR := by ring
        exact ⟨by simpa using hnon, by simpa [samplingU_cast] using hle⟩
    | some out =>
        simp [hcert] at h
        subst r
        intro u hu v hv'
        have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hc0) hv'.1
        have hv1 : v ≤ 1 := hv'.2.trans (by exact_mod_cast hd1)
        have hpow := idealVndfCellPower_unit_closed ax ay eta view heta hv u v hv0 hv1
        have hs := certifySamplingErrorBox_sound ax ay eta view a b c d out hcert u v hu hv'
        dsimp only at hs
        rcases hs with ⟨hjoint, hoh, hnlr, hnlt⟩
        let coef : ℝ := (samplingWeightCoef rho out.cls : ℝ)
        let jup : ℝ := (min 1 (value out.response.response.response.joint.upper) : ℝ)
        have hcoef0 : 0 ≤ coef := by
          dsimp [coef]
          exact_mod_cast samplingWeightCoef_nonneg rho hrho out.cls
        have hle : samplingErrorIntegrand ax ay eta view rho (u, v) ≤ coef * jup := by
          cases hcls : out.cls
          · -- good
            have hgcond := samplingGoodClass_good out.oh out.nlR out.nlT (by rw [← certifySamplingErrorBox_cls ax ay eta view a b c d out hcert]; exact hcls)
            have hohR : (1 / 2 : ℝ) ≤ (value out.oh.lower : ℝ) := by
              have ht := (Rat.cast_le (K := ℝ)).mpr (by simpa using hgcond.1)
              norm_num at ht ⊢; exact ht
            have hnrR : (1 / 16 : ℝ) ≤ (value out.nlR.lower : ℝ) := by
              have ht := (Rat.cast_le (K := ℝ)).mpr (by simpa using hgcond.2.1)
              norm_num at ht ⊢; exact ht
            have hntR : (1 / 16 : ℝ) ≤ (value out.nlT.lower : ℝ) := by
              have ht := (Rat.cast_le (K := ℝ)).mpr (by simpa using hgcond.2.2)
              norm_num at ht ⊢; exact ht
            have hgood : samplingRealGood ax ay eta view (u, v) := by
              unfold samplingRealGood
              exact ⟨le_trans hohR hoh.2.1, le_trans hnrR hnlr.2.1, le_trans hntR hnlt.2.1⟩
            have hcR : (rho : ℝ) ≤ coef := by
              dsimp [coef, samplingWeightCoef]
              rw [hcls]
            exact samplingIntegrand_le_of_good ax ay eta view rho u v coef jup hgood hcR hcoef0
              heta hv hv0 hv1 (le_min hpow.2 hjoint.2.2)
          · -- bad
            have hb := samplingGoodClass_bad out.oh out.nlR out.nlT (by rw [← certifySamplingErrorBox_cls ax ay eta view a b c d out hcert]; exact hcls)
            have hbR : (value out.oh.upper : ℝ) < (1 / 2 : ℝ) := by
              have ht := (Rat.cast_lt (K := ℝ)).mpr (by simpa using hb)
              norm_num at ht ⊢; exact ht
            have hnot : ¬ samplingRealGood ax ay eta view (u, v) := by
              intro hgood
              unfold samplingRealGood at hgood
              exact (not_lt_of_ge hgood.1) (lt_of_le_of_lt hoh.2.2 hbR)
            have hcR : 1 + uR ≤ coef := by
              dsimp [coef, samplingWeightCoef]
              rw [hcls]
              rw [← samplingU_cast]
              norm_num
            exact samplingIntegrand_le_of_not_good ax ay eta view rho u v coef jup hnot hcR hcoef0
              heta hv hv0 hv1 (le_min hpow.2 hjoint.2.2)
          · -- unknown
            by_cases hgood : samplingRealGood ax ay eta view (u, v)
            · have hcR : (rho : ℝ) ≤ coef := by
                dsimp [coef, samplingWeightCoef]
                rw [hcls]
                exact_mod_cast hrho_le
              exact samplingIntegrand_le_of_good ax ay eta view rho u v coef jup hgood hcR hcoef0
                heta hv hv0 hv1 (le_min hpow.2 hjoint.2.2)
            · have hcR : 1 + uR ≤ coef := by
                dsimp [coef, samplingWeightCoef]
                rw [hcls]
                rw [← samplingU_cast]
                norm_num
              exact samplingIntegrand_le_of_not_good ax ay eta view rho u v coef jup hgood hcR hcoef0
                heta hv hv0 hv1 (le_min hpow.2 hjoint.2.2)
        have hnon := samplingErrorIntegrand_nonneg ax ay eta view rho hrho heta hv u v hv0 hv1
        exact ⟨by simpa using hnon, by simpa [samplingU_cast] using hle⟩

/-- Concrete bound on the Smith-mask relative error at the good-set cutoff `nl = 1/16`.
    `norm_num` discharges it because all constants are rational.  This is the key ingredient
    for replacing the coarse `1+u` coefficient on unknown cells by a proved small bound. -/
theorem epsG_at_nl_cutoff :
    MtlxSpec.LobeError.epsG ((2 : ℝ)⁻¹ ^ 24) (MtlxSpec.LobeError.dotErr ((2 : ℝ)⁻¹ ^ 24) 0 / (1 / 16 : ℝ)) ≤ 1 / 10000 := by
  unfold MtlxSpec.LobeError.epsG MtlxSpec.LobeError.epsQ MtlxSpec.LobeError.dotErr
  norm_num

/-- The Fresnel lower-bound constant `Fmin = ½(κ/(η+1)²)²` for the entering IOR pair
    `η = 2/3` (where `κ = |η²-1| = 5/9`).  This is the denominator of the `fres_F_rel`
    relative-error bound; together with the `epsG` cutoff lemma it bounds the per-direction
    error on certified cells. -/
theorem enteringFmin : (1 / 2 : ℝ) * (((5 / 9 : ℝ) / ((2 / 3 : ℝ) + 1) ^ 2)) ^ 2 = 1 / 50 := by
  norm_num

/-- Concrete half-vector dot-error bound for the sampling domain (`B = 1`, `m = 0.499`).
    This is the `eh` used by `dotErr eh / oh` to bound the per-cell incidence error `ec`. -/
theorem halfEdot_bound :
    MtlxSpec.LobeError.hEdot ((2 : ℝ)⁻¹ ^ 24) 1 (499 / 1000) ≤ 1 / 100000 := by
  norm_num [MtlxSpec.LobeError.hEdot, MtlxSpec.LobeError.hES, MtlxSpec.LobeError.hEh,
    MtlxSpec.LobeError.errComp, MtlxSpec.LobeError.hEIv, MtlxSpec.LobeError.hEH2,
    MtlxSpec.LobeError.hE1, MtlxSpec.LobeError.hESum]

/-- `dotErr` is monotone in its input error. -/
theorem dotErr_mono (e : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1 / 100000) :
    MtlxSpec.LobeError.dotErr ((2 : ℝ)⁻¹ ^ 24) e ≤
      MtlxSpec.LobeError.dotErr ((2 : ℝ)⁻¹ ^ 24) (1 / 100000) := by
  unfold MtlxSpec.LobeError.dotErr
  gcongr <;> nlinarith

/-- Per-cell incidence error bound: `ec = hEdot/oh ≤ (1/100000)/ohLo`, using
    `halfEdot_bound` (hEdot is already the dot-error bound). -/
theorem incidenceErr_le (oh ohLo : ℝ) (hohLo : 0 < ohLo) (hle : ohLo ≤ oh) :
    (1 / 100000 : ℝ) / oh ≤ (1 / 100000 : ℝ) / ohLo := by
  gcongr

/-- Concrete Fresnel absolute-error bound on the good domain `oh ≥ 1/2`, with the per-cell
    incidence error at its `hEdot` cutoff and a tangent error of `1/100000`. -/
theorem errF_good_domain :
    MtlxSpec.LobeError.errF ((2 : ℝ)⁻¹ ^ 24) (1 / 50000) (1 / 100000) (2 / 3) (5 / 9) (1 / 2)
      ≤ 1 / 2000 := by
  unfold MtlxSpec.LobeError.errF MtlxSpec.LobeError.errSum MtlxSpec.LobeError.eRs2
    MtlxSpec.LobeError.eRs MtlxSpec.LobeError.eDen MtlxSpec.LobeError.errRp2
    MtlxSpec.LobeError.errRp MtlxSpec.LobeError.kP MtlxSpec.LobeError.ePd
    MtlxSpec.LobeError.errPn MtlxSpec.LobeError.eEtaT MtlxSpec.LobeError.errNum
    MtlxSpec.LobeError.eEtaC
  norm_num

/-- Concrete relative-error bound from `sharp_F`/`sharp_F_abs` on the good domain:
    with `eR2 ≤ 1/2000`, `A ≤ 1/100000`, `S = 10` (so `2 ≤ S²·Fmin`) and `Fmin = 1/50`, the Fresnel
    reflectance has relative error at most `1/32`. -/
theorem epsFsharp_good_domain :
    MtlxSpec.LobeError.epsFsharp ((2 : ℝ)⁻¹ ^ 24) (1 / 2000) (1 / 100000) 10 (1 / 50)
      ≤ 1 / 32 := by
  unfold MtlxSpec.LobeError.epsFsharp
  norm_num

/-- The `sharp_F` side condition `2 ≤ S²·Fmin` for `S = 10`, `Fmin = 1/50`. -/
theorem sharpF_side_condition : (2 : ℝ) ≤ 10 ^ 2 * (1 / 50 : ℝ) := by
  norm_num

/-- Composition of the proved per-factor bounds: Fresnel relative error `≤ 1/32`
    (`epsFsharp_good_domain`), mask error `≤ 1/10000` (`epsG` cutoff), and one final
    binary32 rounding by `u = 2⁻²⁴` (`sampling_weight_rel`) give a sample-weight relative
    error at most `1/30` on the good domain. -/
theorem samplingWeightRel_bound :
    (1 + (1 / 32 : ℝ)) *
        (1 + ((1 + (1 / 10000 : ℝ)) * (1 + ((2 : ℝ)⁻¹ ^ 24)) - 1)) *
        (1 + ((2 : ℝ)⁻¹ ^ 24)) - 1 ≤ 1 / 30 := by
  norm_num

/-- Convert a proved absolute Fresnel error bound (from `fres_F`/`errF_good_domain`) into the
    relative bound consumed by `sampling_weight_rel`, using `F ≥ Fmin = 1/50`.
    The remaining gap is the hypothesis `habs`, i.e. the `fres_F` instantiation. -/
theorem fresnelRel_of_abs_bound {F Fh : ℝ}
    (habs : |Fh - F| ≤ (1 / 2000 : ℝ)) (hF : (1 / 50 : ℝ) ≤ F) :
    MtlxSpec.LobeError.Rel F Fh (1 / 40) := by
  unfold MtlxSpec.LobeError.Rel
  rw [abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 50) hF)]
  have hmul : (1 / 2000 : ℝ) ≤ (1 / 40) * F := by
    nlinarith
  linarith

/-- Proof-of-concept for the per-cell Fl discharge: for concrete entering-pair bits,
    `mul_Fl` plus decidable finite/underflow side conditions prove the `Fl` fact for the
    `η * ch` product used by `fres_F`.  The general per-cell chain follows this pattern. -/
theorem fresnelEtaMulFl_concrete :
    let eta : MtlxSpec.Binary32.Bits := (MtlxSpec.Binary32.roundRat (2 / 3 : Rat)).bits
    let ch : MtlxSpec.Binary32.Bits := (MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits
    MtlxSpec.LobeError.Fl ((2 : ℝ)⁻¹ ^ 24)
      ((MtlxSpec.Binary32.value eta : ℝ) * (MtlxSpec.Binary32.value ch : ℝ))
      ((MtlxSpec.Binary32.value (MtlxSpec.Binary32.mul eta ch).bits : Rat) : ℝ) := by
  dsimp only
  exact (MtlxSpec.LobeError.mul_Fl
    (MtlxSpec.Binary32.roundRat (2 / 3 : Rat)).bits
    (MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)).2

/-- Absolute error of a sample weight `Ŵ·M̂` against `W·M`, from absolute errors on each
    factor.  This is the bad-set bound `M` in `integral_float_error_general`: it is a small
    constant (Fresnel error + mask error + rounding), not the coarse `1+u` times the lobe. -/
theorem sampleWeightAbsErr_le {W Wh M Mh eW eM : ℝ}
    (hW : |Wh - W| ≤ eW) (hM : |Mh - M| ≤ eM)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (heW : 0 ≤ eW) (heM : 0 ≤ eM) :
    |Wh * Mh - W * M| ≤ eW + eM + eW * eM := by
  have hsplit : Wh * Mh - W * M = (Wh - W) * Mh + W * (Mh - M) := by ring
  rw [hsplit]
  have hMh_abs : |Mh| ≤ 1 + eM := by
    calc
      |Mh| = |M + (Mh - M)| := by ring_nf
      _ ≤ |M| + |Mh - M| := abs_add_le _ _
      _ ≤ 1 + eM := by rw [abs_of_nonneg hM0]; linarith
  have hW_abs : |W| ≤ 1 := by rw [abs_of_nonneg hW0]; exact hW1
  calc
    |(Wh - W) * Mh + W * (Mh - M)| ≤ |(Wh - W) * Mh| + |W * (Mh - M)| := abs_add_le _ _
    _ = |Wh - W| * |Mh| + |W| * |Mh - M| := by rw [abs_mul, abs_mul]
    _ ≤ eW * (1 + eM) + 1 * eM := by
      exact add_le_add (mul_le_mul hW hMh_abs (abs_nonneg _) heW)
        (mul_le_mul hW_abs hM (abs_nonneg _) (by norm_num))
    _ = eW + eM + eW * eM := by ring

/-- Concrete incidence and tangent `Rel` hypotheses for `fres_F` at the entering pair
    `η = 2/3`, `c = 9/10` (bits from `roundRat`).  These are the first two hypotheses of
    the per-cell Fresnel instantiation; the remaining `Fl` facts follow the same Rat-level
    `native_decide` pattern. -/
theorem fresnelConcreteIncidence :
    let chQ : Rat := MtlxSpec.Binary32.value
      ((MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits)
    MtlxSpec.LobeError.Rel ((9 / 10 : Rat) : ℝ) (chQ : ℝ) (1 / 100000 : ℝ) := by
  dsimp only
  have hq : |MtlxSpec.Binary32.value ((MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits) -
      (9 / 10 : Rat)| ≤ (1 / 100000 : Rat) * (9 / 10 : Rat) := by
    native_decide
  unfold MtlxSpec.LobeError.Rel
  norm_num
  have hqr : (|MtlxSpec.Binary32.value ((MtlxSpec.Binary32.roundRat (9 / 10 : Rat)).bits) -
      (9 / 10 : Rat)| : ℝ) ≤ (((1 / 100000 : Rat) * (9 / 10 : Rat) : Rat) : ℝ) := by
    exact_mod_cast hq
  norm_num at hqr ⊢
  exact hqr

/-- Full concrete fres_F instantiation for the entering pair at c=9/10. -/
noncomputable abbrev uu : ℝ := ((2:ℝ)⁻¹^24)
def bb (q : Rat) : Bits := (roundRat q).bits
def etaQ : Rat := 2/3
def chQ : Rat := value (bb (9/10))
def Delta : Rat := 206/225
def thQ : Rat := value (sqrt (bb Delta)).bits
def etaCq : Rat := value (bb (etaQ * chQ))
def numQ : Rat := value (bb (etaCq - thQ))
def denQ : Rat := value (bb (etaCq + thQ))
def rsQ : Rat := value (bb (numQ / denQ))
def etaTq : Rat := value (bb (etaQ * thQ))
def pnQ : Rat := value (bb (chQ - etaTq))
def pdQ : Rat := value (bb (chQ + etaTq))
def rpQ : Rat := value (bb (pnQ / pdQ))
def rs2Q : Rat := value (bb (rsQ * rsQ))
def rp2Q : Rat := value (bb (rpQ * rpQ))
def sumQ : Rat := value (bb (rs2Q + rp2Q))
def eDisc : Rat := |value (bb Delta) - Delta| / Delta
noncomputable def etR : ℝ := (eDisc : ℝ) + uu * (1 + (eDisc : ℝ))
noncomputable def tR : ℝ := Real.sqrt ((Delta : Rat) : ℝ)
noncomputable def thR : ℝ := (thQ : ℝ)
-- all Fl facts (verified previously)
noncomputable def FhR : ℝ := (sumQ/2 : ℝ)
noncomputable def FR : ℝ :=
  ((((etaQ:ℝ) * ((9/10:Rat):ℝ) - tR) / ((etaQ:ℝ) * ((9/10:Rat):ℝ) + tR)) ^ 2 +
    ((((9/10:Rat):ℝ) - (etaQ:ℝ) * tR) / (((9/10:Rat):ℝ) + (etaQ:ℝ) * tR)) ^ 2) / 2
theorem fresnelConcreteBound : ∃ Fh : ℝ, |Fh - FR| ≤ MtlxSpec.LobeError.errF MtlxSpec.LobeError.u24 (1/100000) etR (etaQ:ℝ) (5/9) (1/4) := by
  refine ⟨FhR, ?_⟩
  unfold FR
  apply MtlxSpec.LobeError.fres_F (u := MtlxSpec.LobeError.u24) (ec := (1/100000:ℝ)) (et := etR)
    (η := (etaQ:ℝ)) (c := ((9/10:Rat):ℝ)) (t := tR) (ch := (chQ:ℝ)) (th := (thQ:ℝ))
    (κ := (5/9:ℝ)) (cmin := (1/4:ℝ))
    (ηch := (etaCq:ℝ)) (numh := (numQ:ℝ)) (denh := (denQ:ℝ)) (rsh := (rsQ:ℝ))
    (ηth := (etaTq:ℝ)) (pnh := (pnQ:ℝ)) (pdh := (pdQ:ℝ)) (rph := (rpQ:ℝ))
    (rs2h := (rs2Q:ℝ)) (rp2h := (rp2Q:ℝ)) (sumh := (sumQ:ℝ)) (Fh := FhR)
  · exact MtlxSpec.LobeError.u24_nonneg
  · norm_num
  · have he0q : 0 ≤ eDisc := by unfold eDisc Delta; positivity
    have he0r : 0 ≤ (eDisc : ℝ) := by exact_mod_cast he0q
    unfold etR
    have hu := MtlxSpec.LobeError.u24_nonneg
    nlinarith [mul_nonneg hu (by linarith : 0 ≤ 1 + (eDisc:ℝ))]
  · norm_num [etaQ]
  · norm_num
  · norm_num
  · unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
  · unfold tR; rw [← sq, Real.sq_sqrt] <;> norm_num [Delta, etaQ]
  · norm_num [etaQ]
  · have hq : (5/9:Rat) ≤ |etaQ*etaQ - 1| := by norm_num [etaQ]
    have hqr : ((5/9:Rat):ℝ) ≤ ((|etaQ*etaQ - 1| : Rat) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_abs, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, etaQ] using hqr
  · norm_num
  · have htpos : 0 < tR := by unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
    norm_num [etaQ]
    nlinarith
  · unfold chQ; exact MtlxSpec.Certified.fresnelConcreteIncidence
  · -- hth
    have hs := MtlxSpec.LobeError.sqrt_Fl (bb Delta) (by native_decide) (by native_decide) (by native_decide)
    have hdisc : MtlxSpec.LobeError.Rel ((Delta : Rat) : ℝ) (value (bb Delta) : ℝ) (eDisc : ℝ) := by
      have hq0 : (0:Rat) ≤ Delta := by norm_num [Delta]
      have hq : |value (bb Delta) - Delta| ≤ eDisc * Delta := by
        unfold eDisc bb
        field_simp
        native_decide
      unfold MtlxSpec.LobeError.Rel
      norm_num
      rw [abs_of_nonneg (by exact_mod_cast hq0 : (0:ℝ) ≤ ((Delta:Rat):ℝ))]
      have hqr : (|value (bb Delta) - Delta| : ℝ) ≤ ((eDisc * Delta : Rat) : ℝ) := by exact_mod_cast hq
      norm_num at hqr ⊢
      exact hqr
    have he0 : 0 ≤ (eDisc : ℝ) := by
      have hq0 : 0 ≤ eDisc := by unfold eDisc Delta; positivity
      exact_mod_cast hq0
    have he1 : (eDisc : ℝ) ≤ 1 := by
      have hq1 : eDisc ≤ 1 := by unfold eDisc Delta bb; native_decide
      exact_mod_cast hq1
    unfold tR etR
    exact MtlxSpec.LobeError.rel_sqrt (by positivity : 0 ≤ MtlxSpec.LobeError.u24) he0 he1 (by norm_num [Delta]) hdisc hs.2
  · unfold etaCq; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaQ*chQ) false (by native_decide) (by native_decide)).2
  · unfold numQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaCq-thQ) false (by native_decide) (by native_decide)).2
  · unfold denQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaCq+thQ) false (by native_decide) (by native_decide)).2
  · unfold rsQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (numQ/denQ) false (by native_decide) (by native_decide)).2
  · unfold etaTq; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (etaQ*thQ) false (by native_decide) (by native_decide)).2
  · unfold pnQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (chQ-etaTq) false (by native_decide) (by native_decide)).2
  · unfold pdQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (chQ+etaTq) false (by native_decide) (by native_decide)).2
  · unfold rpQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (pnQ/pdQ) false (by native_decide) (by native_decide)).2
  · unfold rs2Q; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (rsQ*rsQ) false (by native_decide) (by native_decide)).2
  · unfold rp2Q; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (rpQ*rpQ) false (by native_decide) (by native_decide)).2
  · unfold sumQ; simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, bb] using (MtlxSpec.LobeError.round_Fl (rs2Q+rp2Q) false (by native_decide) (by native_decide)).2
  · rfl
  · -- hden1: eDen = max(eEtaC(ec), et) + u(1+max(...)) < 1, with et = etR small
    have hEDq : eDisc ≤ (1/1000000:Rat) := by unfold eDisc Delta bb; native_decide
    have hEDr0 : (eDisc : ℝ) ≤ ((1/1000000:Rat):ℝ) := by exact_mod_cast hEDq
    have hEDr : (eDisc : ℝ) ≤ (1/1000000:ℝ) := by simpa using hEDr0
    unfold MtlxSpec.LobeError.eDen etR
    have hu : MtlxSpec.LobeError.u24 = (1/16777216:ℝ) := by norm_num [MtlxSpec.LobeError.u24]
    rw [hu]
    norm_num at hEDr ⊢
    have hcoef : (0:ℝ) ≤ 281475010265089 / 281474976710656 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hEDr hcoef
    norm_num at hmul
    have hbnd : |↑(value (bb Delta)) - ↑(206/225 : Rat)| ≤ 1/1000000 := by
      have hq : |value (bb Delta) - (206/225:Rat)| ≤ (1/1000000:Rat) := by
        unfold bb
        native_decide
      exact_mod_cast hq
    dsimp only [MtlxSpec.LobeError.eEtaC]
    norm_num at hmul ⊢
    have hb : (1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ)*(1+(eDisc:ℝ)) ≤ 2 := by nlinarith
    have hcoef' : (0:ℝ) ≤ 16777217/16777216 := by positivity
    have hmul2 : ((1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ)*(1+(eDisc:ℝ))) * (16777217/16777216:ℝ) ≤ 2 * (16777217/16777216:ℝ) := by
      exact mul_le_mul_of_nonneg_right hb hcoef'
    norm_num at hmul2 ⊢
    have hh1 : max (16877217 / 1677721600000) ((eDisc:ℝ) + 1 / 16777216 * (1 + (eDisc:ℝ))) ≤ 2/100000 := by
      apply max_le
      · norm_num
      · norm_num at hmul ⊢
        nlinarith
    let mx := max (16877217 / 1677721600000) ((eDisc:ℝ) + 1 / 16777216 * (1 + (eDisc:ℝ)))
    change mx + (1 / 16777216) * (1 + mx) < 1
    have hmx : mx ≤ 2/100000 := hh1
    nlinarith
  · -- hpd1, using eDisc <= 1/1000000
    have hEDq : eDisc ≤ (1/1000000:Rat) := by unfold eDisc Delta bb; native_decide
    have hEDr0 : (eDisc : ℝ) ≤ ((1/1000000:Rat):ℝ) := by exact_mod_cast hEDq
    have hEDr : (eDisc : ℝ) ≤ (1/1000000:ℝ) := by simpa using hEDr0
    have hED0q : (0:Rat) ≤ eDisc := by unfold eDisc Delta; positivity
    have hED0 : 0 ≤ (eDisc : ℝ) := by exact_mod_cast hED0q
    unfold MtlxSpec.LobeError.ePd etR
    dsimp only [MtlxSpec.LobeError.eEtaT]
    have hu : MtlxSpec.LobeError.u24 = (1/16777216:ℝ) := by norm_num [MtlxSpec.LobeError.u24]
    rw [hu]
    norm_num at hEDr ⊢
    have hinner : ((1:ℝ) + ((eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ)))) * (16777217 / 16777216) - 1 ≤ (1/100000:ℝ) := by
      have hb : (1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ)) ≤ 2 := by nlinarith
      have hcoef : (0:ℝ) ≤ 16777217/16777216 := by positivity
      have hmul : ((1:ℝ) + (eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ))) * (16777217/16777216:ℝ) ≤ 2 * (16777217/16777216:ℝ) := by
        exact mul_le_mul_of_nonneg_right hb hcoef
      norm_num at hmul ⊢
      linarith
    have hm : max (1/100000 : ℝ) (((1:ℝ) + ((eDisc:ℝ) + (1/16777216:ℝ) * (1 + (eDisc:ℝ)))) * (16777217 / 16777216) - 1) = 1/100000 := by
      rw [max_eq_left hinner]
    rw [hm]
    norm_num


/-- Concrete numeric bound on errF for the instantiated entering-pair error parameters.
    Proved by norm_num over the fully-unrolled errF chain. -/
theorem eDisc_value : eDisc = (71/3456106496:Rat) := by native_decide

theorem etR_le : etR ≤ (1/100000:ℝ) := by
  rw [etR, eDisc_value]
  norm_num [MtlxSpec.LobeError.u24]

theorem errF_concrete_le :
    MtlxSpec.LobeError.errF MtlxSpec.LobeError.u24 (1 / 100000) etR (etaQ : ℝ) (5 / 9) (1 / 4)
      ≤ 1 / 2000 := by
  rw [etR, eDisc_value]
  unfold MtlxSpec.LobeError.errF MtlxSpec.LobeError.errSum MtlxSpec.LobeError.eRs2
    MtlxSpec.LobeError.eRs MtlxSpec.LobeError.eDen MtlxSpec.LobeError.errRp2
    MtlxSpec.LobeError.errRp MtlxSpec.LobeError.kP MtlxSpec.LobeError.ePd
    MtlxSpec.LobeError.errPn MtlxSpec.LobeError.eEtaT MtlxSpec.LobeError.errNum
    MtlxSpec.LobeError.eEtaC
  norm_num [etaQ, MtlxSpec.LobeError.u24]

/-- The concrete Fresnel absolute-error conclusion for the entering pair: bounded by 1/2000. -/
theorem fresnelConcreteAbsBound : ∃ Fh : ℝ, |Fh - FR| ≤ 1 / 2000 := by
  obtain ⟨Fh, h⟩ := fresnelConcreteBound
  exact ⟨Fh, h.trans errF_concrete_le⟩

/-- Concrete relative Fresnel bound: `Rel FR Fh (1/40)`, composed from the absolute bound
    `fresnelConcreteAbsBound` and the lower bound `F ≥ Fmin = 1/50` (via `fres_ge_F0`). -/
theorem fresnelConcreteRelBound : ∃ Fh : ℝ, MtlxSpec.LobeError.Rel FR Fh (1 / 40) := by
  obtain ⟨Fh, h⟩ := fresnelConcreteAbsBound
  refine ⟨Fh, ?_⟩
  apply fresnelRel_of_abs_bound h
  have hF0 : (((2 / 3 : ℝ) - 1) / ((2 / 3 : ℝ) + 1)) ^ 2 = (1 / 25 : ℝ) := by norm_num
  have htpos : 0 < tR := by unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
  have hge := MtlxSpec.LobeError.fres_ge_F0 (η := (2 / 3 : ℝ)) (c := (9 / 10 : ℝ)) (t := tR)
    (by norm_num) (by norm_num) htpos (by norm_num [MtlxSpec.LobeError.kEta])
  rw [hF0] at hge
  have hFR : FR = ((((3 / 5 : ℝ) - tR) / ((3 / 5 : ℝ) + tR)) ^ 2 +
      (((9 / 10 : ℝ) - (2 / 3 : ℝ) * tR) / ((9 / 10 : ℝ) + (2 / 3 : ℝ) * tR)) ^ 2) / 2 := by
    unfold FR etaQ
    norm_num
  rw [hFR]
  norm_num at hge ⊢
  exact le_trans (by norm_num : (1 / 50 : ℝ) ≤ 1 / 25) hge

/-- Tight bound on the sharp-Fresnel relative error.  The actual value is about 6e-4
    (dominated by `eR2 = 1/2000`); the earlier `≤ 1/32` was extremely loose.  With this bound,
    `sharp_F` yields a relative Fresnel error within the `~1e-3` reserve target. -/
theorem epsFsharp_tight :
    MtlxSpec.LobeError.epsFsharp ((2 : ℝ)⁻¹ ^ 24) (1 / 2000) (1 / 100000) 10 (1 / 50) ≤ 1 / 1000 := by
  unfold MtlxSpec.LobeError.epsFsharp
  norm_num

end MtlxSpec.Certified
