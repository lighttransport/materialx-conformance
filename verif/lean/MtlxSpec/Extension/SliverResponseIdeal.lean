import Mathlib
import MtlxSpec.Extension.SliverIdeal
import MtlxSpec.SamplingErrorLeaf

/-!
EXT-SUPPORT: EXT-001 — real half-cell response certificates for sliver bounds.

`certifyStretchedView` includes a binary32 schedule-error gate used by the finite
sampler theorems.  The ideal sliver set only depends on the real cap geometry, so
the response and sampling-error pipelines below use
`certifyIdealVndfHalfCellReal` instead.  This drops the schedule gate while
preserving every enclosure and classification conclusion.

The optional weighted leaf accepts a sound rational incidence-range callback.
If the callback returns `none`, the incidence enclosure from the real response
certificate is used.  Good cells have zero weighted mass; bad and unknown cells
use the real joint response upper bound (clamped at one).

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

open Binary32 Real MtlxSpec.Transport Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Ideal response cell certification without the binary32 schedule gate. -/
def certifyIdealVndfResponseCellReal (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) : Option IdealVndfResponseCellCertificate := do
  let half ← certifyIdealVndfHalfCellReal ax ay view a b c d
  let response ← certifyHalfResponseCell (idealHalfCellBox half.half) view ax ay eta
  some ⟨half,response⟩

/-- The real response certificate encloses the exact joint reflection and
transmission power throughout the UV rectangle. -/
theorem certifyIdealVndfResponseCellReal_sound (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) (out : IdealVndfResponseCellCertificate)
    (h : certifyIdealVndfResponseCellReal ax ay eta view a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    out.response.response.joint.Contains
      (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view
        (anisotropicCapHalf (value ax) (value ay) view.realVector u v))) +
       anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view
        (anisotropicCapHalf (value ax) (value ay) view.realVector u v)))) := by
  unfold certifyIdealVndfResponseCellReal at h
  obtain ⟨half,hh,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨response,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact halfResponseCell_real _ view ax ay eta response hr _
    (certifyIdealVndfHalfCellReal_sound ax ay view a b c d half hh u v hu hv)

/-- Sampling-error cell certification on the real ideal half-cell pipeline. -/
def certifySamplingErrorBoxReal (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) : Option SamplingErrorBoxCertificate := do
  let resp ← certifyIdealVndfResponseCellReal ax ay eta view a b c d
  let oh := resp.response.geometry.reflection.incidence
  let nlr := resp.response.geometry.reflection.z
  let nlt ← rangeNeg resp.response.geometry.z
  some ⟨resp,oh,nlr,nlt,samplingGoodClass oh nlr nlt⟩

/-- The real sampling-error certificate preserves all four conclusions of
`certifySamplingErrorBox_sound`. -/
theorem certifySamplingErrorBoxReal_sound (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) (out : SamplingErrorBoxCertificate)
    (h : certifySamplingErrorBoxReal ax ay eta view a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    let half := anisotropicCapHalf (value ax) (value ay) view.realVector u v
    (out.response.response.response.joint).Contains (idealVndfCellPower ax ay eta view u v) ∧
    out.oh.Contains (dot view.realVector half) ∧
    out.nlR.Contains (reflected view.realVector half 2) ∧
    out.nlT.Contains (-(normalizedReal (transmitted (value eta) view.realVector half) 2)) := by
  unfold certifySamplingErrorBoxReal at h
  obtain ⟨resp,hresp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨nlt,hnlt,h⟩ := bindSome_exists _ _ _ h
  let respJoint := resp.response.response.joint
  let respOh := resp.response.geometry.reflection.incidence
  let respNlR := resp.response.geometry.reflection.z
  cases Option.some.inj h
  dsimp only
  let half := anisotropicCapHalf (value ax) (value ay) view.realVector u v
  -- Unpack the real response certificate.
  unfold certifyIdealVndfResponseCellReal at hresp
  obtain ⟨hcell,hhcell,hresp⟩ := bindSome_exists _ _ _ hresp
  obtain ⟨response,hresponse,hresp⟩ := bindSome_exists _ _ _ hresp
  cases Option.some.inj hresp
  -- Lobe-power enclosure.
  have hjoint : respJoint.Contains
      (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv
        (halfCellIdealScalars ax ay eta view half)) +
       anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv
        (halfCellIdealScalars ax ay eta view half))) :=
    halfResponseCell_real _ view ax ay eta response hresponse half
      (certifyIdealVndfHalfCellReal_sound ax ay view a b c d hcell hhcell u v hu hv)
  -- Half-vector enclosure.
  have hhalf := certifyIdealVndfHalfCellReal_sound ax ay view a b c d hcell hhcell u v hu hv
  -- Unpack the half-response certificate.
  unfold certifyHalfResponseCell at hresponse
  split_ifs at hresponse with hf
  obtain ⟨g,hg,hresponse⟩ := bindSome_exists _ _ _ hresponse
  obtain ⟨nz,hnz,hresponse⟩ := bindSome_exists _ _ _ hresponse
  obtain ⟨r,hr,hresponse⟩ := bindSome_exists _ _ _ hresponse
  cases Option.some.inj hresponse
  have hgs := certifyHalfTransmissionCell_sources (idealHalfCellBox hcell.half) view eta g hg
  have hgrs := certifyHalfReflectionCell_sources (idealHalfCellBox hcell.half) view g.reflection hgs.2.1
  have href := halfReflectionCell_real (idealHalfCellBox hcell.half) view g.reflection hgs.2.1 half hhalf
  have htrans := halfTransmissionCell_real (idealHalfCellBox hcell.half) view eta g hg half hhalf
  have hneg := rangeNeg_sound g.z nlt
    (normalizedReal (transmitted (value eta) view.realVector half) 2) htrans.2.2 hnlt
  constructor
  · simpa only [idealVndfCellPower] using hjoint
  constructor
  · exact by simpa only [respOh] using href.1
  constructor
  · exact by simpa only [respNlR] using href.2.2.2
  · exact hneg

/-- Classify a rational incidence interval `[lower, upper]` against `t`. -/
def sliverRangeClass (t : Rat) (range : Rat × Rat) : SliverOhClass :=
  if range.2 < t then .bad
  else if t ≤ range.1 then .good
  else .unknown

theorem sliverRangeClass_bad {t : Rat} {range : Rat × Rat}
    (h : sliverRangeClass t range = .bad) : range.2 < t := by
  by_contra hn
  unfold sliverRangeClass at h
  rw [ite_eq_right hn] at h
  by_cases hg : t ≤ range.1
  · rw [ite_eq_left hg] at h
    contradiction
  · rw [ite_eq_right hg] at h
    contradiction

theorem sliverRangeClass_good {t : Rat} {range : Rat × Rat}
    (h : sliverRangeClass t range = .good) : t ≤ range.1 := by
  by_contra hn
  have hb : ¬ range.2 < t := by
    intro hb
    unfold sliverRangeClass at h
    rw [ite_eq_left hb] at h
    contradiction
  unfold sliverRangeClass at h
  rw [ite_eq_right hb,ite_eq_right hn] at h
  contradiction

/-- Weighted sliver leaf using the real response certificate and an optional
sound rational incidence-range callback.  A `none` callback result falls back to
the incidence enclosure supplied by the real response certificate. -/
def sliverWeightedLeafReal (t : Rat) (ax ay eta : Bits) (view : BitVec3)
    (incidence : Rat → Rat → Rat → Rat → Option (Rat × Rat))
    (a b c d : Rat) : Option IntegralBounds :=
  if ¬(0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) then none else
    match certifySamplingErrorBoxReal ax ay eta view a b c d with
    | none => some ⟨0,1⟩
    | some cert =>
        let range := (incidence a b c d).getD
          (value cert.oh.lower,value cert.oh.upper)
        let up := min 1 (value cert.response.response.response.joint.upper)
        some ⟨0,if sliverRangeClass t range = .good then 0 else up⟩

/-- Soundness of the weighted real sliver leaf for the joint lobe power times
the sliver indicator. -/
theorem sliverWeightedLeafReal_sound (t : Rat) (ax ay eta : Bits) (view : BitVec3)
    (incidence : Rat → Rat → Rat → Rat → Option (Rat × Rat))
    (hincidence : ∀ a b c d range, incidence a b c d = some range →
      ∀ u v, (a : ℝ) ≤ u ∧ u ≤ (b : ℝ) → (c : ℝ) ≤ v ∧ v ≤ (d : ℝ) →
        (range.1 : ℝ) ≤ dot view.realVector
          (anisotropicCapHalf (value ax) (value ay) view.realVector u v) ∧
        dot view.realVector
          (anisotropicCapHalf (value ax) (value ay) view.realVector u v) ≤ (range.2 : ℝ))
    (heta : 0 ≤ value eta) (hvz : 0 < value view.z)
    (a b c d : Rat) (r : IntegralBounds)
    (h : sliverWeightedLeafReal t ax ay eta view incidence a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ => idealVndfCellPower ax ay eta view p.1 p.2 *
        (sliverUvSet t ax ay view).indicator (fun _ => (1 : ℝ)) p) a b c d r := by
  classical
  unfold sliverWeightedLeafReal at h
  split_ifs at h with hguard
  · obtain ⟨ha0,hab,hb1,hc0,hcd,hd1⟩ := hguard
    cases hco : certifySamplingErrorBoxReal ax ay eta view a b c d with
    | none =>
        simp [hco] at h
        subst r
        intro u hu v hv
        have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hc0) hv.1
        have hv1 : v ≤ 1 := hv.2.trans (by exact_mod_cast hd1)
        have hpow := idealVndfCellPower_unit_closed ax ay eta view heta hvz u v hv0 hv1
        by_cases hp : (u,v) ∈ sliverUvSet t ax ay view
        · simp [hp, Set.indicator_of_mem, IntegralBounds.Contains]
          exact ⟨hpow.1,hpow.2⟩
        · simp [hp, Set.indicator_of_notMem, IntegralBounds.Contains]
    | some cert =>
        simp only [hco] at h
        cases Option.some.inj h
        let range := (incidence a b c d).getD
          (value cert.oh.lower,value cert.oh.upper)
        let up : Rat := min 1 (value cert.response.response.response.joint.upper)
        change RectangleRangeContains
          (fun p : ℝ × ℝ => idealVndfCellPower ax ay eta view p.1 p.2 *
            (sliverUvSet t ax ay view).indicator (fun _ => (1 : ℝ)) p) a b c d
          ⟨0,if sliverRangeClass t range = .good then 0 else up⟩
        intro u hu v hv
        have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hc0) hv.1
        have hv1 : v ≤ 1 := hv.2.trans (by exact_mod_cast hd1)
        have hpow := idealVndfCellPower_unit_closed ax ay eta view heta hvz u v hv0 hv1
        have hs := certifySamplingErrorBoxReal_sound ax ay eta view a b c d cert hco u v hu hv
        dsimp only at hs
        have hrange : (range.1 : ℝ) ≤ dot view.realVector
            (anisotropicCapHalf (value ax) (value ay) view.realVector u v) ∧
            dot view.realVector
              (anisotropicCapHalf (value ax) (value ay) view.realVector u v) ≤ (range.2 : ℝ) := by
          dsimp [range]
          cases hi : incidence a b c d with
          | none =>
              have hc := hs.2.1
              exact ⟨by simpa using hc.2.1,by simpa using hc.2.2⟩
          | some e => exact hincidence a b c d e hi u v hu hv
        have hpowle : idealVndfCellPower ax ay eta view u v ≤ (up : ℝ) := by
          simpa [up] using le_min hpow.2 hs.1.2.2
        by_cases hp : (u,v) ∈ sliverUvSet t ax ay view
        · have hnotgood : sliverRangeClass t range ≠ .good := by
            intro hgood
            have hg := sliverRangeClass_good hgood
            have hlo : (t : ℝ) ≤ (range.1 : ℝ) := (Rat.cast_le (K := ℝ)).mpr hg
            have hge : (t : ℝ) ≤ dot view.realVector
                (anisotropicCapHalf (value ax) (value ay) view.realVector u v) :=
              le_trans hlo hrange.1
            have hnotmem : (u,v) ∉ sliverUvSet t ax ay view := by
              simpa only [sliverUvSet, Set.mem_ofPred_eq] using not_lt.mpr hge
            exact hnotmem hp
          have hupper : (if sliverRangeClass t range = .good then (0 : Rat) else up) = up := by
            simp [hnotgood]
          simp [hp, Set.indicator_of_mem, hupper, IntegralBounds.Contains]
          exact ⟨hpow.1,hpowle⟩
        · have hup0 : (0 : ℝ) ≤ (up : ℝ) := le_trans hpow.1 hpowle
          dsimp only
          rw [Set.indicator_of_notMem hp]
          simp only [mul_zero, IntegralBounds.Contains, Rat.cast_zero]
          constructor
          · exact le_rfl
          · split_ifs
            · norm_num
            · exact hup0

end MtlxSpec.Certified
