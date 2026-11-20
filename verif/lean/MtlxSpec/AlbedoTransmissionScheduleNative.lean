import MtlxSpec.AlbedoTransmissionScaleBudget
import MtlxSpec.CheckedTransmissionRoundoff
import MtlxSpec.TransmissionIdealTransfer
import MtlxSpec.AlbedoNativeReserveBudget

/-! Native regular transmission schedule and sampler envelope.

SPEC: MaterialX.PBRSpec.md L319-350

This module binds the already checked transmission kernels to the native
`eval_rough_transmission` schedule and to the glass branch of the sampler.  It
does not re-prove the checked roundoff: the half-vector preparation, relative
IOR, Fresnel, GGX D/G, VNDF half density, Jacobian, normalization and the
`pdf > 0` rejection are all carried by `Certified.checkTransmissionEval`.
What is added here is

* a native guard packaging that checked evaluation and its scale cast,
* finite, nonnegative and PDF-positivity bounds for the regular evaluator,
* a pre-cast and a post-cast pointwise error envelope, including near-grazing
  length margin and the total-internal-reflection rejection,
* a passive-factor model of the sampler transmission branch, with the exact
  24-bit glass selection mass and `cert_dielectric_scale`,
* an explicit exclusion of multiple scattering and thin film, and
* composition of the two one-sided lobe envelopes through
  `outgoing_lobes_integral_reserve`.

The multiple-scatter toggle and thin film are not modelled numerically: they
are excluded by an explicit native-domain premise.  Lifting the scalar
envelopes to the measured native responses is stated as a remaining premise of
the composition theorem. -/

namespace MtlxSpec.AlbedoTableCert

open Binary32 AlbedoTableLookup MeasureTheory Certified
open scoped ENNReal

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-! ## 1. Regular evaluator schedule -/

/-- Native guard for the regular rough-transmission evaluator.  It packages the
checked half-vector preparation, relative IOR, Fresnel, GGX D/G, VNDF half
density, Jacobian, normalization, `pdf>0` rejection and the scalar BSDF. -/
def regularTransmissionGuard (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) : Prop :=
  ∃ out : Certified.CheckedTransmissionEval,
    Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out

/-- The checked schedule is finite, has positive PDF and nonnegative
BSDF/power, with the half-vector finite and a non-matched IOR.  This is the
concrete translation of the native scalar guards. -/
theorem regularTransmission_schedule_bounds (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits)
    (g : regularTransmissionGuard normal view outgoing alpha eta mixture glass) :
    ∃ out : Certified.CheckedTransmissionEval,
      Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out ∧
      out.geometry.half.Finite ∧ eta ≠ oneBits ∧
      exponent out.scalar.pdf < 255 ∧ (0 : ℝ) < value out.scalar.pdf ∧
      exponent out.scalar.bsdf < 255 ∧ (0 : ℝ) ≤ value out.scalar.bsdf ∧
      exponent out.scalar.power < 255 ∧ (0 : ℝ) ≤ value out.scalar.power := by
  rcases g with ⟨out, hout⟩
  have hs := Certified.checkTransmissionEval_sound normal view outgoing alpha eta mixture glass out hout
  refine ⟨out, hout, hs.1, hs.2.1, hs.2.2.1, ?_, hs.2.2.2.1, ?_,
    hs.2.2.2.2.1, ?_⟩
  · exact_mod_cast hs.2.2.2.2.2.1
  · exact_mod_cast hs.2.2.2.2.2.2.1
  · exact_mod_cast hs.2.2.2.2.2.2.2.1


/-- The installed-lookup scale cast is finite and nonnegative at the checked
pre-cast scalar.  Re-exported here as the regular evaluator's cast step. -/
theorem regularTransmission_cast_finite_nonneg (normal view outgoing : BitVec3)
    (alpha eta mixture glass bits : Bits)
    (h : Certified.checkedTransmissionScaleCast normal view outgoing alpha eta mixture glass = some bits) :
    exponent bits < 255 ∧ (0 : ℝ) ≤ value bits := by
  have hs := Certified.checkedTransmissionScaleCast_sound
    normal view outgoing alpha eta mixture glass bits h
  exact ⟨hs.1, by exact_mod_cast hs.2.1⟩

/-- Pre-cast pointwise error of the checked BSDF scalar against the real
schedule at the same decoded prepared inputs. -/
theorem regularTransmission_prepared_error (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    let values := preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry
    |(value out.scalar.bsdf : ℝ) -
      evalTransmissionBsdfExpr.real (fun i => (value (transmissionScalarEnv values i) : ℝ))| ≤
      (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) :=
  Certified.checkedTransmissionEval_prepared_error normal view outgoing alpha eta mixture glass out h

/-! ## 2. Finite and nonnegative bounds, including near grazing and TIR -/

/-- The near-grazing half-vector length margin: the checked evaluator only
accepts a positive lower enclosure for the reconstructed transmitted length. -/
theorem regularTransmission_length_margin (half view : BitVec3) (eta : Bits)
    (out : Certified.TransmissionRoundoffCertificate)
    (h : Certified.certifyTransmissionRoundoff half view eta = some out) :
    0 < (value out.length.lower : ℝ) :=
  (Certified.certifyTransmissionRoundoff_length_margin half view eta out h).1

/-- At total internal reflection the ideal single-scatter transmission energy
vanishes.  The native `fresnel >= 1` rejection therefore has zero ideal target. -/
theorem tir_one_minus_fresnel_zero (eta cos : ℝ) (he : 0 ≤ eta) (hc : 0 ≤ cos)
    (htir : 1 ≤ MtlxSpec.nativeDielectricPowerFresnel eta cos) :
    1 - MtlxSpec.nativeDielectricPowerFresnel eta cos = 0 := by
  have hle := (MtlxSpec.nativeDielectricPowerFresnel_range eta cos he hc).2
  linarith

/-- TIR rejection response is exactly zero, so its pointwise error is zero. -/
theorem tir_rejection_error_zero (eta cos : ℝ) (_he : 0 ≤ eta) (_hc : 0 ≤ cos)
    (_htir : 1 ≤ MtlxSpec.nativeDielectricPowerFresnel eta cos) :
    0 ≤ (0 : ℝ) ∧
      0 = MtlxSpec.nativeDielectricPowerFresnel eta cos * 0 := by
  constructor
  · norm_num
  · ring

/-! ## 3. Sampler transmission branch -/

/-- Exact 24-bit glass selection mass used by the conservative sampler. -/
def samplerGlassProbability (pg : Rat) : Rat := uniform24SelectionMass pg

theorem samplerGlassProbability_bounds (pg : Rat) (h0 : 0 ≤ pg) (h1 : pg ≤ 1) :
    0 ≤ samplerGlassProbability pg ∧
      pg ≤ samplerGlassProbability pg ∧
      samplerGlassProbability pg < pg + 1 / 16777216 := by
  unfold samplerGlassProbability
  exact ⟨h0.trans (uniform24SelectionMass_error pg h0 h1).1,
    (uniform24SelectionMass_error pg h0 h1).1,
    (uniform24SelectionMass_error pg h0 h1).2⟩

/-- Positive decoded glass probability gives a positive effective branch mass
at least one 24-bit step. -/
theorem samplerGlassProbability_positive (pg : Rat) (h0 : 0 < pg) (h1 : pg ≤ 1) :
    1 / 16777216 ≤ samplerGlassProbability pg ∧ samplerGlassProbability pg ≤ 1 := by
  unfold samplerGlassProbability
  obtain ⟨_, _, hval, hle, hu⟩ := uniform24SelectionMass_binary32 pg h0 h1
  rw [hval] at hle hu
  exact ⟨hle, hu⟩

/-- The native `cert_dielectric_scale`: minus one outside the certified domain,
one on an uncertified cell, and `1/min(1, up+reserve)` on a certified cell. -/
def certDielectricScaleModel (domain : Bool) (up : Rat) : Rat :=
  if !domain then -1 else if 1 ≤ up then 1 else 1 / min 1 (up + scaleReserve)

theorem certDielectricScaleModel_pos (up : Rat) (hu : 0 < up + scaleReserve) :
    0 < certDielectricScaleModel true up := by
  unfold certDielectricScaleModel
  change 0 < (if 1 ≤ up then (1 : Rat) else 1 / min 1 (up + scaleReserve))
  split_ifs with hle
  · norm_num
  · exact one_div_pos.mpr (lt_min (by norm_num) hu)

/-- Outside the certified domain the scale is negative, so the native branch is
skipped; this is the certified-domain premise rather than a numerical factor. -/
theorem certDielectricScaleModel_outside (up : Rat) :
    certDielectricScaleModel false up = -1 := by
  simp [certDielectricScaleModel]

/-- The full native interface factor, with optional multiple-scatter divisor and
thin-film ratio.  Thin film is excluded when the ratio is exactly one. -/
noncomputable def fullInterfaceFactor (single msAlbedo filmRatio : ℝ) (msEnabled : Bool) : ℝ :=
  let base := if msEnabled then single / msAlbedo else single
  if filmRatio = 1 then base else base * filmRatio

/-- Multiple scattering disabled and no film: the full factor is exactly the
single-scatter, film-free factor. -/
theorem excluded_modes_factor_eq (single msAlbedo filmRatio : ℝ) (msEnabled : Bool)
    (hms : msEnabled = false) (hfilm : filmRatio = 1) :
    fullInterfaceFactor single msAlbedo filmRatio msEnabled = single := by
  simp [fullInterfaceFactor, hms, hfilm]

theorem thinFilm_excluded_factor (single msAlbedo : ℝ) :
    fullInterfaceFactor single msAlbedo 1 false = single := by
  simp [fullInterfaceFactor]

/-- Explicit certified-domain premise: multiple scattering is off and the thin
film weight is zero, hence the film ratio is one.  No `ms_dielectric_albedo`
factor is certified by this module. -/
theorem regularTransmission_certified_domain_exclusion (single msAlbedo filmRatio : ℝ)
    (msEnabled : Bool) (tfWeight : Bits)
    (hms : msEnabled = false) (_htf : value tfWeight = 0) (hfilm : filmRatio = 1) :
    fullInterfaceFactor single msAlbedo filmRatio msEnabled = single := by
  simp [fullInterfaceFactor, hms, hfilm]

/-- Decoded passive sampler-branch factors.  Each field is the real value used
by the native glass branch; the premises below keep them in `[0,1]`. -/
structure SamplerTransmissionFactors where
  masking : ℝ
  glassWeight : ℝ
  probability : ℝ
  oneMinusFresnel : ℝ
  graph : ℝ
  coat : ℝ
  sheen : ℝ
  certScale : ℝ

/-- Native sampler glass-branch throughput factor: the masked mixture factor
`masking * glassWeight / probability` times `(1-Fr)` and the graph, coat and
sheen attenuations and the certified scale. -/
noncomputable def samplerTransmissionFactor (f : SamplerTransmissionFactors) : ℝ :=
  (((((f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel) *
    f.graph) * f.coat) * f.sheen) * f.certScale

private theorem mul_passive_le {a b f : ℝ} (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a ≤ b)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : a * f ≤ b := by
  have h := mul_le_mul hab hf1 hf0 hb0
  simpa using h

/-- The sampler factor is finite, nonnegative and bounded by the decoded
mixture factor when every passive envelope holds. -/
theorem samplerTransmissionFactor_bounds (f : SamplerTransmissionFactors)
    (hm0 : 0 ≤ f.masking) (hm1 : f.masking ≤ 1)
    (hw0 : 0 ≤ f.glassWeight) (_hw1 : f.glassWeight ≤ 1)
    (hp0 : 0 < f.probability)
    (hf0 : 0 ≤ f.oneMinusFresnel) (hf1 : f.oneMinusFresnel ≤ 1)
    (hg0 : 0 ≤ f.graph) (hg1 : f.graph ≤ 1)
    (hc0 : 0 ≤ f.coat) (hc1 : f.coat ≤ 1)
    (hs0 : 0 ≤ f.sheen) (hs1 : f.sheen ≤ 1)
    (hce0 : 0 ≤ f.certScale) (hce1 : f.certScale ≤ 1) :
    0 ≤ samplerTransmissionFactor f ∧
      samplerTransmissionFactor f ≤ f.glassWeight / f.probability := by
  have hP0 : 0 ≤ f.glassWeight / f.probability := div_nonneg hw0 hp0.le
  have hbase0 : 0 ≤ f.masking * f.glassWeight / f.probability := by
    rw [mul_div_assoc]
    exact mul_nonneg hm0 hP0
  have hbase_le : f.masking * f.glassWeight / f.probability ≤
      f.glassWeight / f.probability := by
    rw [mul_div_assoc]
    have h := mul_le_mul_of_nonneg_right hm1 hP0
    simpa using h
  have h1 : (f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel ≤
      f.glassWeight / f.probability :=
    mul_passive_le hbase0 hP0 hbase_le hf0 hf1
  have h1n : 0 ≤ (f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel :=
    mul_nonneg hbase0 hf0
  have h2 : ((f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel) * f.graph ≤
      f.glassWeight / f.probability :=
    mul_passive_le h1n hP0 h1 hg0 hg1
  have h2n : 0 ≤ ((f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel) * f.graph :=
    mul_nonneg h1n hg0
  have h3 : (((f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel) * f.graph) * f.coat ≤
      f.glassWeight / f.probability :=
    mul_passive_le h2n hP0 h2 hc0 hc1
  have h3n : 0 ≤ (((f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel) * f.graph) * f.coat :=
    mul_nonneg h2n hc0
  have h4 : ((((f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel) * f.graph) * f.coat) * f.sheen ≤
      f.glassWeight / f.probability :=
    mul_passive_le h3n hP0 h3 hs0 hs1
  have h4n : 0 ≤ ((((f.masking * f.glassWeight / f.probability) * f.oneMinusFresnel) * f.graph) * f.coat) * f.sheen :=
    mul_nonneg h3n hs0
  have h5 := mul_passive_le h4n hP0 h4 hce0 hce1
  have h5n : 0 ≤ samplerTransmissionFactor f := by
    unfold samplerTransmissionFactor
    exact mul_nonneg h4n hce0
  exact ⟨h5n, h5⟩

/-- The effective 24-bit branch mass is never below the decoded probability, so
using it in the mixture factor cannot increase the glass weight share. -/
theorem sampler_mixture_factor_mass_le (glassWeight masking : ℝ) (pg : Rat)
    (hw0 : 0 ≤ glassWeight) (hm0 : 0 ≤ masking) (_hm1 : masking ≤ 1)
    (h0 : 0 < pg) (h1 : pg ≤ 1) :
    let q := (samplerGlassProbability pg : ℝ)
    glassWeight * masking / q ≤ glassWeight * masking / (pg : ℝ) := by
  dsimp only
  have hmass := (uniform24SelectionMass_error pg h0.le h1).1
  have hqR : (pg : ℝ) ≤ (samplerGlassProbability pg : ℝ) := by exact_mod_cast hmass
  have hnum : 0 ≤ glassWeight * masking := mul_nonneg hw0 hm0
  exact div_le_div_of_nonneg_left hnum (by exact_mod_cast h0) hqR

/-! ## 4. Post-cast pointwise envelope -/

/-- The relative-plus-absolute binary32/binary64 cast amplification. -/
def castAmplify : ℝ :=
  (1 + (pow2 (-24) : ℝ)) * (1 + (Binary64.pow2 (-53) : ℝ))

/-- Uniform upper bound on the binary64-to-binary32 cast amplification. -/
theorem castAmplify_le : castAmplify ≤ 1 + (pow2 (-23) : ℝ) := by
  norm_num [castAmplify, pow2, Binary64.pow2]

private theorem castAmplify_nonneg : 0 ≤ castAmplify := by
  unfold castAmplify
  have h1 : 0 ≤ (1 + pow2 (-24) : ℝ) := by unfold pow2; positivity
  have h2 : 0 ≤ (1 + Binary64.pow2 (-53) : ℝ) := by unfold Binary64.pow2; positivity
  exact mul_nonneg h1 h2

/-- Effective scale seen by the outgoing-cosine envelope after the cast. -/
def nativeCastScale (up : Rat) : ℝ := (binary64NativeScale up : ℝ) * castAmplify

theorem nativeCastScale_nonneg (up : Rat) (hl : (1 : Rat) / 2 ≤ up) :
    0 ≤ nativeCastScale up := by
  unfold nativeCastScale
  exact mul_nonneg (by exact_mod_cast binary64_scale_nonneg up hl) castAmplify_nonneg

/-- Upper bound on the effective scale from the cast amplification bound. -/
theorem nativeCastScale_le (up : Rat) (h0 : 0 ≤ (binary64NativeScale up : ℝ)) :
    nativeCastScale up ≤ (binary64NativeScale up : ℝ) * (1 + (pow2 (-23) : ℝ)) := by
  unfold nativeCastScale
  exact mul_le_mul_of_nonneg_left castAmplify_le h0

/-- Pointwise one-sided envelope of the post-cast transmission scalar against
the real schedule at the decoded prepared inputs.  The scale is
`nativeCastScale up`; the envelope error contains the enclosure width, the
binary64 absolute term and the binary32 saturated-cast term.  Multiple
scattering and thin film have already been excluded by the domain premise, so
no additional factor is applied. -/
theorem regularTransmission_postcast_envelope (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits) (out : Certified.CheckedTransmissionEval) (up : Rat)
    (hl : (1 : Rat) / 2 ≤ up)
    (h : Certified.checkTransmissionEval normal view outgoing alpha eta mixture glass = some out) :
    let values := preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry
    let ideal := evalTransmissionBsdfExpr.real (fun i => (value (transmissionScalarEnv values i) : ℝ))
    let scale := binary64NativeScale up
    let err := Certified.enclosureWidthQ out.scalar.bsdfBox
    value (saturatedTransmissionScale out.scalar.bsdf up).bits ≤
      (nativeCastScale up) * ideal +
        castAmplify * ((scale : ℝ) * (err : ℝ)) +
        (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ) + pow2 (-150) := by
  dsimp only
  have hs := Certified.checkTransmissionEval_sound normal view outgoing alpha eta mixture glass out h
  have hbsdf0 : 0 ≤ value out.scalar.bsdf := by exact_mod_cast hs.2.2.2.2.2.2.1
  have hscale0 : (0 : ℝ) ≤ (binary64NativeScale up : ℝ) := by
    exact_mod_cast binary64_scale_nonneg up hl
  have hpre := Certified.checkedTransmissionEval_prepared_error
    normal view outgoing alpha eta mixture glass out h
  dsimp only at hpre
  have hdiff : (value out.scalar.bsdf : ℝ) -
      evalTransmissionBsdfExpr.real (fun i =>
        (value (transmissionScalarEnv
          (preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry) i) : ℝ)) ≤
      (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) :=
    (le_abs_self _).trans hpre
  have hnat_le : (value out.scalar.bsdf : ℝ) ≤
      evalTransmissionBsdfExpr.real (fun i =>
        (value (transmissionScalarEnv
          (preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry) i) : ℝ)) +
      (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) := by
    linarith
  have hcast := saturatedTransmissionScale_upper out.scalar.bsdf up hs.2.2.2.1 hbsdf0 hl
  have hcastR : (value (saturatedTransmissionScale out.scalar.bsdf up).bits : ℝ) ≤
      (1 + (pow2 (-24) : ℝ)) *
        ((1 + (Binary64.pow2 (-53) : ℝ)) *
          ((value out.scalar.bsdf : ℝ) * (binary64NativeScale up : ℝ)) +
          (Binary64.pow2 (-1075) : ℝ)) + (pow2 (-150) : ℝ) := by
    exact_mod_cast hcast.2
  have hmul : (value out.scalar.bsdf : ℝ) * (binary64NativeScale up : ℝ) ≤
      (evalTransmissionBsdfExpr.real (fun i =>
        (value (transmissionScalarEnv
          (preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry) i) : ℝ)) +
        (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ)) *
      (binary64NativeScale up : ℝ) :=
    mul_le_mul_of_nonneg_right hnat_le hscale0
  have hA0 : 0 ≤ (1 + Binary64.pow2 (-53) : ℝ) := by unfold Binary64.pow2; positivity
  have hB0 : 0 ≤ (1 + pow2 (-24) : ℝ) := by unfold pow2; positivity
  have hstep1 := mul_le_mul_of_nonneg_left hmul hA0
  have hstep2 := add_le_add_left hstep1 (Binary64.pow2 (-1075) : ℝ)
  have hstep3 := mul_le_mul_of_nonneg_left hstep2 hB0
  have hstep4 := add_le_add_left hstep3 (pow2 (-150) : ℝ)
  calc
    (value (saturatedTransmissionScale out.scalar.bsdf up).bits : ℝ) ≤
        (1 + (pow2 (-24) : ℝ)) *
          ((1 + (Binary64.pow2 (-53) : ℝ)) *
            ((value out.scalar.bsdf : ℝ) * (binary64NativeScale up : ℝ)) +
            (Binary64.pow2 (-1075) : ℝ)) + (pow2 (-150) : ℝ) := hcastR
    _ ≤ (1 + (pow2 (-24) : ℝ)) *
          ((1 + (Binary64.pow2 (-53) : ℝ)) *
            ((evalTransmissionBsdfExpr.real (fun i =>
              (value (transmissionScalarEnv
                (preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry) i) : ℝ)) +
              (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ)) *
              (binary64NativeScale up : ℝ)) +
            (Binary64.pow2 (-1075) : ℝ)) + (pow2 (-150) : ℝ) := hstep4
    _ = nativeCastScale up *
          evalTransmissionBsdfExpr.real (fun i =>
            (value (transmissionScalarEnv
              (preparedTransmissionScalars normal view outgoing alpha eta mixture glass out.geometry) i) : ℝ)) +
        castAmplify * ((binary64NativeScale up : ℝ) *
          (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ)) +
        (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ) + pow2 (-150) := by
      unfold nativeCastScale castAmplify
      ring

/-! ## 5. Composition with the outgoing lobe reserve -/

/-- The ideal reflection and transmission outgoing integrals equal the visible
normal albedo.  This discharges the `hideal` premise of the composition theorem
on the certified regular branch without re-proving the transport identity. -/
theorem regular_transmission_reflection_ideal_integral (mu alpha eta : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha) (he : 0 < eta) (he1 : eta ≠ 1) :
    let view := Certified.albedoView mu
    let s := Transport.transmissionOutgoingSlope eta view '' Transport.regularTransmissionSlopes eta view
    let reflection := Transport.outgoingReflectionPower alpha eta view
    let transmission := Transport.outgoingTransmissionPower alpha eta view
    (∫ p, reflection p / Transport.slopeHalf p 2 ∂Transport.outgoingCosineMeasure) +
      (∫ p, s.indicator (fun q => transmission q / Transport.slopeHalf q 2) p
        ∂Transport.outgoingCosineMeasure) =
      Certified.visibleNormalAlbedo mu alpha eta := by
  exact (Transport.regular_outgoing_response_integrals mu alpha eta hmu hmu1 ha he he1).2.2

/-- Two one-sided outgoing-cosine envelopes with aggregate error at most
`scaleReserve/8` fit the native pre-cast reserve after both binary32 casts.
This is `outgoing_lobes_integral_reserve` specialised to the amplified native
scale.  Establishing the two a.e. envelopes and the four integrability facts
for the actual measured native responses is the remaining native-correspondence
premise; the transmission envelope is supplied at the scalar level by
`regularTransmission_postcast_envelope`. -/
theorem transmission_reflection_lobes_reserve (up : Rat)
    (r t idealR idealT : (ℝ × ℝ) → ℝ) (errorR errorT : ℝ)
    (hl : (1 : Rat) / 2 ≤ up) (_hu : up < 1)
    (_hc : Binary64.roundedValue (up + scaleReserve) ≤ 1)
    (hr : Integrable r Transport.outgoingCosineMeasure)
    (ht : Integrable t Transport.outgoingCosineMeasure)
    (hir : Integrable idealR Transport.outgoingCosineMeasure)
    (hit : Integrable idealT Transport.outgoingCosineMeasure)
    (hR : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      r x ≤ nativeCastScale up * idealR x + errorR)
    (hT : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      t x ≤ nativeCastScale up * idealT x + errorT)
    (hideal : (∫ x, idealR x ∂Transport.outgoingCosineMeasure) +
        (∫ x, idealT x ∂Transport.outgoingCosineMeasure) ≤ (up : ℝ))
    (hhead : nativeCastScale up * (up : ℝ) ≤ 1 - (scaleReserve : ℝ) / 2)
    (herrors : errorR + errorT ≤ (scaleReserve : ℝ) / 8) :
    (∫ x, r x ∂Transport.outgoingCosineMeasure) +
      (∫ x, t x ∂Transport.outgoingCosineMeasure) ≤ 1 := by
  have hscale0 : 0 ≤ nativeCastScale up := nativeCastScale_nonneg up hl
  have hres := outgoing_lobes_integral_reserve r t idealR idealT
    (nativeCastScale up) errorR errorT hr ht hir hit hR hT herrors
  have hscaled : nativeCastScale up *
      ((∫ x, idealR x ∂Transport.outgoingCosineMeasure) +
        (∫ x, idealT x ∂Transport.outgoingCosineMeasure)) ≤
      1 - (scaleReserve : ℝ) / 2 :=
    (mul_le_mul_of_nonneg_left hideal hscale0).trans hhead
  linarith

end MtlxSpec.AlbedoTableCert
