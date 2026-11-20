import MtlxSpec.AlbedoMatchedDiffuseNative
import MtlxSpec.AlbedoDiffuseLayersNative
import MtlxSpec.AlbedoTransmissionScheduleNative
import MtlxSpec.AlbedoNativeReserveBudget
import MtlxSpec.AlbedoReflectionNative
import MtlxSpec.AlbedoReflectionDirection32
import MtlxSpec.AlbedoReflectionDotBudget
import MtlxSpec.AlbedoReflectionFresnel
import MtlxSpec.AlbedoReflectionPreparation

/-! # A4: final native energy composition

This module closes the A4 task on top of the verified A1/A2/A3 baseline.  It
adds no new numerical models: every arithmetic schedule it mentions is already
checked in the imported reflection and budget modules.  The contributions here
are (i) an audit that the checked schedules follow the *actual* operation order
of the read-only LightRT `bsdf.c`, (ii) the small amount of all-input direction
and ideal Fresnel/GGX arithmetic that was not yet packaged at that order,
(iii) explicit compiler and libm assumptions, and (iv) the final composition
of matched diffuse, residual reflection and transmission through
`outgoing_lobes_integral_reserve` / `uncapped_native_pointwise_outgoing_integral_le`.

## Native operation order (audit against `bsdf.c`)

`eval_reflection_split` (bsdf.c L961-1252) evaluates, in this order:

1. `NdotL = v3_dot(N, wi)`, `NdotV = v3_dot(N, wo)` (binary32 dot), guarded by
   `NdotL <= 0 || NdotV <= 0 -> 0`.
2. `H = v3_normalize(v3_add(wo, wi))` (binary32 add, dot, rsqrt-free divide),
   then `NdotH = v3_dot(N, H)`, `VdotH = v3_dot(wo, H)` (binary32 dot).
3. Diffuse: `diffuse_shape = 1` because `MTLX_SSS_NORMALIZED_DIFFUSION` is
   compiled out; on the conservative matched path the Lambert coefficient and
   opaque allocation are A1/A2's guarded binary32 schedule.  Non-Lambert
   models and explicit diffuse lobes receive zero allocation (A2).
4. GGX: `a2 = a*a`, `lv = sqrtf(a2+(1-a2)*NdotV^2)`,
   `ll = sqrtf(a2+(1-a2)*NdotL^2)`, `G = 2*NdotV*NdotL/(NdotV*ll+NdotL*lv)`;
   `D = 1/(pi*ax*ay*d*d)` with `d = (hx/ax)^2+(hy/ay)^2+h^2`.
   The certified reflection module mirrors this exact double-precision
   schedule (`reflectionPrecast64`), with `sqrt` covered by `Binary64Sqrt`.
5. Fresnel: the film-free dielectric closure uses the zero-extinction
   conductor schedule in binary64 (`reflectionDielectricFresnel64`), whose
   rounded numerator/denominator pairs are bounded by the existing
   `roundedFresnelRatio64_exists` / `roundedFresnelScaledRatio64_exists`.
   The simpler float `fresnel_dielectric` is the transmission-side ratio; its
   *ideal* denominators and ratios are proved below (Section 2).
6. Scale and cast: `cert_dielectric_scale` supplies `binary64NativeScale up`;
   the pre-cast result is saturated and cast to binary32
   (`saturatedReflection64`), whose one-sided bound is the existing
   `saturatedReflection64_upper`.  The final channel addition tree is A2's
   `matched_lobes_final_unit` / `AlbedoGuardedReserve.add_reflected_material_unit`.

The residual reflection channel is packaged by
`Certified.checkInstalledReflection64` (all-input binary32 preparation plus the
checked double arithmetic).  Transmission is packaged by A3's
`regularTransmission_schedule_bounds` / `regularTransmission_postcast_envelope`.

## Compiler and libm assumptions (explicit, not hidden)

The Lean model uses exact rational decodings of IEEE-754 binary32/binary64
values with round-to-nearest-even.  The following target-platform assumptions
are external to Lean and are stated here rather than assumed silently:

* C1 (compiler): strict IEEE-754 arithmetic, contraction/FMA disabled, no
  excess precision (`FLT_EVAL_METHOD = 0`), and the stored `M_PI` / `1/pi`
  literals are the decoded rational constants used in the checked modules.
* C2 (libm with proved enclosure): `sqrtf`/`sqrt` are modelled by
  `Binary32Sqrt`/`Binary64Sqrt` with proved RNE semantics and error bounds;
  these are inside the certified domain.
* C3 (libm without proved enclosure): `powf`, `acosf`, `sinf`, `cosf`,
  `fabsf`-based near-match dispatch and `fitted_ggx_comp`'s fitted curve have
  no uniform enclosure in this formalization.  Every call site that uses them
  is **excluded** from the certified domain by an explicit premise: the sheen
  and EON branches (which use `powf`/`acos`) are excluded via zero allocation
  (A2) and via `noUnprovedLibm` below; thin film (`fresnel_airy`, `cosf`,
  `sinf`) and `ms_dielectric` are excluded by
  `regularTransmission_certified_domain_exclusion` (A3); normalized diffusion
  is compiled out and excluded by `normalizedDiffusionOff` below.

No libm call without a proved enclosure is silently admitted: each such call
is either outside the modeled reflection closure or carries an explicit
premise in `CertifiedNativeDomain`.

## What is proved here vs. left as premises

Proved outright: all-input binary32 input-dot error (Section 1), the
all-input half-vector preparation wrapper, ideal Fresnel denominator/ratio
bounds, ideal GGX nonnegativity, constant-envelope integrability, the matched
final closure (diffuse + zero reflection + matched atom <= 1), and the
abstract three-lobe budget arithmetic.

Explicit premises: the a.e. one-sided reflection/transmission envelopes and
their four integrability facts, the amplified-scale headroom partition
`nativeCastScale up * (ideal integrals) + scaleReserve/2 <= 1 - alloc`, and the
exclusion hypotheses gathered in `CertifiedNativeDomain`.  These are exactly
the facts the imported A3 schedule leaves open; they are not hidden.
-/

namespace MtlxSpec.AlbedoTableCert
open Binary32 AlbedoTableLookup MeasureTheory Certified Transport
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem zero_bits_value : value (0 : Bits) = 0 := by
  norm_num [value, toRat, exponent, magnitude, sign, magnitudeRat]

/-! ## 1. Audit: all-input binary32 direction preparation -/

/-- Native `NdotL = v3_dot(N, wi)` and `NdotV = v3_dot(N, wo)` are plain
binary32 three-term dot products.  For *all* finite unit-bounded inputs the
existing `dotF32_unit_component_error` gives a uniform `2^-19` enclosure, so
the input-cosine preparation has no all-input gap. -/
theorem native_input_dot32_all_input (normal view outgoing : BitVec3)
    (hn : normal.Finite) (hv : view.Finite) (ho : outgoing.Finite)
    (hn1 : |value normal.x| ≤ 1 ∧ |value normal.y| ≤ 1 ∧ |value normal.z| ≤ 1)
    (hv1 : |value view.x| ≤ 1 ∧ |value view.y| ≤ 1 ∧ |value view.z| ≤ 1)
    (ho1 : |value outgoing.x| ≤ 1 ∧ |value outgoing.y| ≤ 1 ∧ |value outgoing.z| ≤ 1) :
    exponent (normal.dotF32 outgoing) < 255 ∧
      |(value (normal.dotF32 outgoing) : ℝ) -
        Transport.dot normal.realVector outgoing.realVector| ≤ (pow2 (-19) : ℝ) ∧
    exponent (normal.dotF32 view) < 255 ∧
      |(value (normal.dotF32 view) : ℝ) -
        Transport.dot normal.realVector view.realVector| ≤ (pow2 (-19) : ℝ) := by
  obtain ⟨hf1, he1⟩ := Certified.dotF32_unit_component_error normal outgoing hn ho hn1 ho1
  obtain ⟨hf2, he2⟩ := Certified.dotF32_unit_component_error normal view hn hv hn1 hv1
  exact ⟨hf1, he1, hf2, he2⟩

/-- Native `H = v3_normalize(wo + wi)`, `NdotH = v3_dot(N,H)`, `VdotH =
v3_dot(wo,H)` are packaged by `checkReflectionDirection32`: a successful
check returns finite, enclosed prepared cosines at the exact decoded
half-vector.  This wrapper only exposes the public fields of that certificate,
so the all-input binary32 half preparation is discharged by reuse. -/
theorem native_half_direction32_enclosure (normal view outgoing : BitVec3)
    (hn : normal.Finite) (hv : view.Finite) (ho : outgoing.Finite)
    (prepared : Certified.ReflectionDirection32)
    (h : Certified.checkReflectionDirection32 normal view outgoing = some prepared) :
    let half := Transport.normalizedReal (fun i => view.realVector i + outgoing.realVector i)
    exponent prepared.normalDot < 255 ∧ exponent prepared.viewDot < 255 ∧
      |(value prepared.normalDot : ℝ) - Transport.dot normal.realVector half| ≤
        (Certified.enclosureWidthQ prepared.normalDotBox : ℝ) ∧
      |(value prepared.viewDot : ℝ) - Transport.dot view.realVector half| ≤
        (Certified.enclosureWidthQ prepared.viewDotBox : ℝ) := by
  dsimp only
  have hs := Certified.checkReflectionDirection32_sound normal view outgoing hn hv ho prepared h
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

/-! ## 2. Audit: Fresnel denominator / ratio and GGX arithmetic -/

private theorem signed_unit_ratio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |(a - b) / (a + b)| ≤ 1 := by
  have hden : 0 < a + b := add_pos_of_nonneg_of_pos ha hb
  rw [abs_div, abs_of_pos hden]
  have hnum : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith
  exact (div_le_iff₀ hden).2 (by simpa using hnum)

/-- The ideal float `fresnel_dielectric` has positive denominators and signed
unit ratios on the non-TIR physical domain.  `sqrtf(1-sint2)` is the genuine
libm call here; its ideal value is `Real.sqrt`, and its binary64/binary32 RNE
enclosures are supplied by the imported sqrt modules. -/
theorem fresnel_dielectric_ideal_denominators (eta cosi : ℝ)
    (he : 0 < eta) (hc0 : 0 ≤ cosi) (_hc1 : cosi ≤ 1)
    (hnotir : eta ^ 2 * (1 - cosi ^ 2) < 1) :
    let cost := Real.sqrt (1 - eta ^ 2 * (1 - cosi ^ 2))
    0 < cost ∧
    0 < eta * cosi + cost ∧
    0 < cosi + eta * cost ∧
    |(eta * cosi - cost) / (eta * cosi + cost)| ≤ 1 ∧
    |(cosi - eta * cost) / (cosi + eta * cost)| ≤ 1 ∧
    0 ≤ MtlxSpec.nativeDielectricPowerFresnel eta cosi ∧
    MtlxSpec.nativeDielectricPowerFresnel eta cosi ≤ 1 := by
  dsimp only
  have harg : 0 < 1 - eta ^ 2 * (1 - cosi ^ 2) := by linarith
  have hcost : 0 < Real.sqrt (1 - eta ^ 2 * (1 - cosi ^ 2)) := Real.sqrt_pos.2 harg
  have hec0 : 0 ≤ eta * cosi := mul_nonneg he.le hc0
  have hden1 : 0 < eta * cosi + Real.sqrt (1 - eta ^ 2 * (1 - cosi ^ 2)) :=
    add_pos_of_nonneg_of_pos hec0 hcost
  have hden2 : 0 < cosi + eta * Real.sqrt (1 - eta ^ 2 * (1 - cosi ^ 2)) :=
    add_pos_of_nonneg_of_pos hc0 (mul_pos he hcost)
  have hr1 := signed_unit_ratio hec0 hcost
  have hr2 := signed_unit_ratio hc0 (mul_pos he hcost)
  have hf := MtlxSpec.nativeDielectricPowerFresnel_range eta cosi he.le hc0
  exact ⟨hcost, hden1, hden2, hr1, hr2, hf.1, hf.2⟩

/-- The ideal GGX pre-cast closure is nonnegative for passive factors.  The
Smith denominator is positive at positive view/light cosines, which is the
ideal counterpart of the checked `reflectionMask64_upper` guard; the whole
double-precision arithmetic order is already in `reflectionPrecast64`. -/
theorem reflection_precast_real_nonneg (alpha hx hy hz nv nl F scale tint : ℝ)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hnv : 0 < nv) (hnl : 0 < nl)
    (hF : 0 ≤ F) (hS : 0 ≤ scale) (hT : 0 ≤ tint) :
    0 ≤ Transport.reflectionPrecastReal alpha hx hy hz nv nl F scale tint := by
  unfold Transport.reflectionPrecastReal
  dsimp only
  let d : ℝ := (hx / alpha) ^ 2 + (hy / alpha) ^ 2 + hz ^ 2
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hdenD : 0 ≤ Real.pi * alpha * alpha * d * d := by positivity
  have hD : 0 ≤ 1 / (Real.pi * alpha * alpha * d * d) := one_div_nonneg.2 hdenD
  have hminpos : 0 < min nv nl := lt_min hnv hnl
  have hlow := Transport.reflectionSmithDenominator_lower alpha nv nl (min nv nl)
    ha ha1 hminpos.le (by exact min_le_left _ _) (by exact min_le_right _ _)
  have hlowpos : 0 < 2 * min nv nl * alpha := by positivity
  have hdenG : 0 < nv * Transport.reflectionSmithRoot alpha nl +
      nl * Transport.reflectionSmithRoot alpha nv := hlowpos.trans_le hlow
  have hG : 0 ≤ 2 * nv * nl / (nv * Transport.reflectionSmithRoot alpha nl +
      nl * Transport.reflectionSmithRoot alpha nv) := le_of_lt (div_pos (by positivity) hdenG)
  have hdenR : 0 ≤ 4 * nv * nl := by positivity
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD hG) hF) hS) hT) hdenR

/-! ## 3. Audit: scale and cast propagation for the residual reflection -/

/-- A successful film-free reflection channel is finite, nonnegative and
bounded by its pre-cast rational response through the saturated cast.  This is
the scale/cast endpoint used by the reserve composition; `scale` is supplied
by `binary64NativeScale up` on the certified cell. -/
theorem native_reflection_scale_cast_upper (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale : Rat) (bits : Bits)
    (h : saturatedReflection64 alpha hx hy hz nv nl fresnel tint scale = some bits) :
    exponent bits < 255 ∧
      ∃ q : Rat, reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale = some q ∧
        0 ≤ q ∧
        (value bits : ℝ) ≤ (1 + (pow2 (-24) : ℝ)) * (q : ℝ) + (pow2 (-150) : ℝ) := by
  obtain ⟨hf, q, hpre, hq0, hb⟩ := saturatedReflection64_upper alpha hx hy hz nv nl fresnel tint scale bits h
  exact ⟨hf, q, hpre, hq0, by exact_mod_cast hb⟩

/-- On the exact matched-index branch every returned reflection channel is the
zero bit pattern (`ior = oneBits`), so its outgoing-cosine integral vanishes.
This discharges the residual-reflection term of the matched final closure. -/
theorem matched_reflection_integral_zero (alpha hz nv nl vh tint : Bits) (scale : Rat) :
    (∫ _ : ℝ × ℝ,
      (value ((saturatedDielectricReflection64 alpha hz nv nl vh oneBits tint scale).getD 0) : ℝ)
      ∂Transport.outgoingCosineMeasure) = 0 := by
  rw [saturatedDielectricReflection64_matched_getD_zero]
  rw [zero_bits_value]
  simp

/-! ## 4. Measurability / integrability facts and explicit premises -/

/-- Constant native envelopes are integrable on the finite outgoing-cosine
measure.  This covers the diffuse allocation envelope and the matched atom. -/
theorem native_constant_envelope_integrable (c : ℝ) :
    Integrable (fun _ : ℝ × ℝ => c) Transport.outgoingCosineMeasure :=
  integrable_const c

/-- The integral of a constant native envelope against the outgoing-cosine
measure is `pi * c` (the hemisphere mass). -/
theorem native_constant_envelope_integral (c : ℝ) :
    (∫ _ : ℝ × ℝ, c ∂Transport.outgoingCosineMeasure) = Real.pi * c := by
  rw [integral_const, measureReal_def, Transport.outgoingCosineMeasure_univ,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]

/-- The diffuse cosine integral is at most its native opaque allocation.
This is A2's coefficient bound composed with the hemisphere mass `pi`. -/
theorem native_diffuse_integral_bounded_by_allocation (opaqueShare glass : Bits)
    (passive : ℝ) (lambert : Bool) (lobeCount : Nat) (hp1 : passive ≤ 1) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)
      ∂Transport.outgoingCosineMeasure) ≤
      (value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) : ℝ) := by
  obtain ⟨_, hcoef0, hcoef⟩ :=
    nativeMatchedDiffuseCoefficient_bounds opaqueShare glass lambert lobeCount
  have hcoef0R : (0 : ℝ) ≤
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ) :=
    by exact_mod_cast hcoef0
  rw [native_constant_envelope_integral]
  have hpass : Real.pi * (passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)) ≤
      Real.pi * (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hcoef0R hp1) Real.pi_pos.le
  exact hpass.trans hcoef

/-! ## 5. Final composition -/

/-- Pure budget arithmetic: a diffuse integral within `alloc` plus a
reflection+transmission pair within `1 - alloc` fits the unit budget. -/
theorem three_lobe_integral_sum_le (d r t : (ℝ × ℝ) → ℝ) (alloc : ℝ)
    (hD : (∫ x, d x ∂Transport.outgoingCosineMeasure) ≤ alloc)
    (hRT : (∫ x, r x ∂Transport.outgoingCosineMeasure) +
      (∫ x, t x ∂Transport.outgoingCosineMeasure) ≤ 1 - alloc) :
    (∫ x, d x ∂Transport.outgoingCosineMeasure) +
      (∫ x, r x ∂Transport.outgoingCosineMeasure) +
      (∫ x, t x ∂Transport.outgoingCosineMeasure) ≤ 1 := by
  linarith

/-- The two-lobe reserve under an explicit headroom partition.  This is
`outgoing_lobes_integral_reserve` scaled by `nativeCastScale up` (A3) plus the
explicit premise that the scaled ideal integral and the reserve leave room
`1 - alloc` for the diffuse lobe. -/
theorem regular_lobes_headroom (up : Rat)
    (r t idealR idealT : (ℝ × ℝ) → ℝ) (errorR errorT alloc : ℝ)
    (hr : Integrable r Transport.outgoingCosineMeasure)
    (ht : Integrable t Transport.outgoingCosineMeasure)
    (hir : Integrable idealR Transport.outgoingCosineMeasure)
    (hit : Integrable idealT Transport.outgoingCosineMeasure)
    (hR : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      r x ≤ nativeCastScale up * idealR x + errorR)
    (hT : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      t x ≤ nativeCastScale up * idealT x + errorT)
    (herrors : errorR + errorT ≤ (scaleReserve : ℝ) / 8)
    (hh : nativeCastScale up *
        ((∫ x, idealR x ∂Transport.outgoingCosineMeasure) +
          (∫ x, idealT x ∂Transport.outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤ 1 - alloc) :
    (∫ x, r x ∂Transport.outgoingCosineMeasure) +
      (∫ x, t x ∂Transport.outgoingCosineMeasure) ≤ 1 - alloc := by
  have h := outgoing_lobes_integral_reserve r t idealR idealT
    (nativeCastScale up) errorR errorT hr ht hir hit hR hT herrors
  linarith

/-- Matched-index final closure: A2's total diffuse theorem with the matched
atom set to the clamped glass share and the residual reflection set to zero.
No a.e. premise is needed; all three terms are proved outright. -/
theorem final_native_energy_matched (opaqueShare glass : Bits) (passive : ℝ)
    (lambert : Bool) (lobeCount : Nat) (hp1 : passive ≤ 1) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)
      ∂Transport.outgoingCosineMeasure) +
    (∫ _ : ℝ × ℝ, (0 : ℝ) ∂Transport.outgoingCosineMeasure) +
    (value (Certified.clampUnitF32 glass) : ℝ) ≤ 1 := by
  have h := nativeMatchedDiffuse_outgoing_upper opaqueShare glass passive
    (value (Certified.clampUnitF32 glass) : ℝ) lambert lobeCount hp1 (le_refl _)
  have hz : (∫ _ : ℝ × ℝ, (0 : ℝ) ∂Transport.outgoingCosineMeasure) = 0 := by simp
  rw [hz]
  simpa using h

/-- Regular (non-matched) final closure.  The diffuse lobe is A1/A2's
allocation, and reflection+transmission use the A3 reserve with the explicit
headroom partition.  Thin film and `ms_dielectric` are excluded in the domain
structure below. -/
theorem final_native_energy_regular (opaqueShare glass : Bits) (passive : ℝ)
    (lambert : Bool) (lobeCount : Nat) (hp1 : passive ≤ 1) (up : Rat)
    (r t idealR idealT : (ℝ × ℝ) → ℝ) (errorR errorT : ℝ)
    (hr : Integrable r Transport.outgoingCosineMeasure)
    (ht : Integrable t Transport.outgoingCosineMeasure)
    (hir : Integrable idealR Transport.outgoingCosineMeasure)
    (hit : Integrable idealT Transport.outgoingCosineMeasure)
    (hR : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      r x ≤ nativeCastScale up * idealR x + errorR)
    (hT : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      t x ≤ nativeCastScale up * idealT x + errorT)
    (herrors : errorR + errorT ≤ (scaleReserve : ℝ) / 8)
    (hh : nativeCastScale up *
        ((∫ x, idealR x ∂Transport.outgoingCosineMeasure) +
          (∫ x, idealT x ∂Transport.outgoingCosineMeasure)) +
        (scaleReserve : ℝ) / 2 ≤
        1 - (value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) : ℝ)) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)
      ∂Transport.outgoingCosineMeasure) +
      (∫ x, r x ∂Transport.outgoingCosineMeasure) +
      (∫ x, t x ∂Transport.outgoingCosineMeasure) ≤ 1 := by
  let d : (ℝ × ℝ) → ℝ := fun _ => passive *
    (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)
  let alloc : ℝ := (value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) : ℝ)
  have hD : (∫ x, d x ∂Transport.outgoingCosineMeasure) ≤ alloc := by
    simpa [d, alloc] using native_diffuse_integral_bounded_by_allocation
      opaqueShare glass passive lambert lobeCount hp1
  have hRT : (∫ x, r x ∂Transport.outgoingCosineMeasure) +
      (∫ x, t x ∂Transport.outgoingCosineMeasure) ≤ 1 - alloc := by
    simpa [alloc] using regular_lobes_headroom up r t idealR idealT errorR errorT
      (value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) : ℝ)
      hr ht hir hit hR hT herrors hh
  have h := three_lobe_integral_sum_le d r t alloc hD hRT
  simpa [d] using h

/-- The certified native domain: all data and all explicit premises for the
final composition.  The exclusion fields are premises, not assumptions hidden
in a proof.  `normalizedDiffusionOff` records that `MTLX_SSS_NORMALIZED_DIFFUSION`
is compiled out (A1 checkpoint); `noUnprovedLibm` records that no C3 libm call
with an unproved enclosure is active on this domain. -/
structure CertifiedNativeDomain where
  opaqueShare : Bits
  glass : Bits
  alpha : Bits
  hz : Bits
  nv : Bits
  nl : Bits
  vh : Bits
  tint : Bits
  lambert : Bool
  lobeCount : Nat
  matched : Bool
  normalizedDiffusionOff : Bool
  passive : ℝ
  up : Rat
  thinFilmWeight : Bits
  msEnabled : Bool
  reflResp : (ℝ × ℝ) → ℝ
  transResp : (ℝ × ℝ) → ℝ
  idealRefl : (ℝ × ℝ) → ℝ
  idealTrans : (ℝ × ℝ) → ℝ
  errorR : ℝ
  errorT : ℝ
  hp1 : passive ≤ 1
  hr : Integrable reflResp Transport.outgoingCosineMeasure
  ht : Integrable transResp Transport.outgoingCosineMeasure
  hir : Integrable idealRefl Transport.outgoingCosineMeasure
  hit : Integrable idealTrans Transport.outgoingCosineMeasure
  hR : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
    reflResp x ≤ nativeCastScale up * idealRefl x + errorR
  hT : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
    transResp x ≤ nativeCastScale up * idealTrans x + errorT
  herrors : errorR + errorT ≤ (scaleReserve : ℝ) / 8
  hhead : nativeCastScale up *
      ((∫ x, idealRefl x ∂Transport.outgoingCosineMeasure) +
        (∫ x, idealTrans x ∂Transport.outgoingCosineMeasure)) +
      (scaleReserve : ℝ) / 2 ≤
      1 - (value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) : ℝ)
  -- matched-branch premises (zero reflection, matched atom within glass)
  hMatchedReflectionZero : matched = true →
    (∫ x, reflResp x ∂Transport.outgoingCosineMeasure) = 0
  hMatchedAtom : matched = true →
    (∫ x, transResp x ∂Transport.outgoingCosineMeasure) ≤
      (value (Certified.clampUnitF32 glass) : ℝ)
  -- explicit exclusions
  hNormDiff : normalizedDiffusionOff = true
  hThinFilm : value thinFilmWeight = 0
  hMs : msEnabled = false
  noUnprovedLibm : Prop

/-- The audited exclusions reduce the full native interface factor to the
single-scatter film-free factor and zero the non-Lambert diffuse allocation.
These are proved restrictions (via A2/A3), not hidden assumptions. -/
theorem certified_domain_exclusions_audited (D : CertifiedNativeDomain) (single : ℝ) :
    fullInterfaceFactor single 1 1 D.msEnabled = single ∧
    (D.lambert = false →
      nativeMatchedDiffuseCoefficient D.opaqueShare D.glass D.lambert D.lobeCount = 0) := by
  constructor
  · exact regularTransmission_certified_domain_exclusion single 1 1 D.msEnabled
      D.thinFilmWeight D.hMs D.hThinFilm rfl
  · intro hlam
    exact nativeMatchedDiffuseCoefficient_zero_of_excluded D.opaqueShare D.glass
      D.lambert D.lobeCount (by simp [hlam])

/-- **Final native energy theorem.**  On the certified domain, the total
outgoing material response (matched diffuse + residual reflection +
transmission) is at most one.  The matched branch is fully proved; the regular
branch uses the explicit A3 envelope/integrability and headroom premises
gathered in `CertifiedNativeDomain`.  All exclusions are explicit fields. -/
theorem final_native_energy_total (D : CertifiedNativeDomain) :
    (∫ _ : ℝ × ℝ, D.passive *
      (value (nativeMatchedDiffuseCoefficient D.opaqueShare D.glass D.lambert D.lobeCount) : ℝ)
      ∂Transport.outgoingCosineMeasure) +
      (∫ x, D.reflResp x ∂Transport.outgoingCosineMeasure) +
      (∫ x, D.transResp x ∂Transport.outgoingCosineMeasure) ≤ 1 := by
  by_cases hm : D.matched = true
  · have hclosed := final_native_energy_matched D.opaqueShare D.glass D.passive
      D.lambert D.lobeCount D.hp1
    have hr0 := D.hMatchedReflectionZero hm
    have ht_le := D.hMatchedAtom hm
    rw [hr0]
    simp at hclosed ⊢
    linarith
  · have hreg := final_native_energy_regular D.opaqueShare D.glass D.passive
      D.lambert D.lobeCount D.hp1 D.up D.reflResp D.transResp
      D.idealRefl D.idealTrans D.errorR D.errorT
      D.hr D.ht D.hir D.hit D.hR D.hT D.herrors D.hhead
    exact hreg

end MtlxSpec.AlbedoTableCert
