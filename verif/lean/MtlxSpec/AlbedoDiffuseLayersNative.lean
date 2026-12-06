import MtlxSpec.AlbedoMatchedDiffuseNative
import MtlxSpec.EnergyEONIntegral
import MtlxSpec.OpenPBRIntegrated
import MtlxSpec.OpenPBR

/-! Native matched diffuse layers: totality, EON binding, passive envelopes.

This module extends the A1 result in `AlbedoMatchedDiffuseNative` (the Lambert
branch composes with the matched glass atom under one) to the *totality* of the
patched matched diffuse domain, and adds conservative bindings for the parts of
the native diffuse stack that A1 did not model.

The workspace overlay (`bsdf.c`) makes the following changes, only on the
conservative matched-index path:

* the opaque share is capped by the native predecessor `nativeOpaqueCap`;
* non-Lambert diffuse models and explicit diffuse lobes get **zero** opaque
  allocation (the local alloy cannot certify their integrated energy);
* `diffuse_shape` is exactly one because `MTLX_SSS_NORMALIZED_DIFFUSION` is
  compiled out in the read-only reference;
* base/subsurface colors and the diffuse attenuation envelope are projected
  into `[0,1]` before multiplication.

We model the effective allocation as a `Bits` value that is zero on every
excluded configuration.  The A1 budget and Lambert-coefficient bounds then give
a single unconditional outgoing-energy theorem for *all* diffuse models and lobe
counts (Section 1).  Section 2 gives the honest EON situation: the ideal EON
albedo bound from `EnergyEON*` is connected to a passive per-channel envelope,
and the native `eon_diffuse` branch is handled by an explicit exclusion whose
missing premise is documented rather than assumed.  Section 3 collects the
passive per-channel color / attenuation / lobe-weight product lemmas and feeds
them into the final addition tree of `AlbedoGuardedReserve`.  Section 4 uses the
existing OpenPBR coat theorems and states the layer-composition premises
explicitly. -/

namespace MtlxSpec.AlbedoTableCert
open AlbedoTableLookup Binary32 MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem zero_bits_finite : exponent (0 : Bits) < 255 := by decide +kernel
private theorem zero_bits_value : value (0 : Bits) = 0 := by
  norm_num [value, toRat, exponent, magnitude, sign, magnitudeRat]

/-! ## 1. Totality of the matched diffuse theorem under the native exclusions -/

/-- The effective matched opaque allocation after the A2 exclusions.  A
    non-Lambert model (`lambert = false`) or any explicit diffuse lobe
    (`lobeCount > 0`) receives zero opaque diffuse energy, matching
    `if (diffuse_model != LAMBERT || lobe_count > 0) allocation = 0`. -/
def nativeMatchedDiffuseAllocation (opaqueShare glass : Bits) (lambert : Bool) (lobeCount : Nat) : Bits :=
  if lambert = true ∧ lobeCount = 0 then nativeOpaqueAllocation opaqueShare glass else 0

/-- The matched Lambert coefficient applied to the effective allocation.  In
    excluded configurations this is `matched_lambert_coefficient(0) = 0`. -/
def nativeMatchedDiffuseCoefficient (opaqueShare glass : Bits) (lambert : Bool) (lobeCount : Nat) : Bits :=
  nativeLambertCoefficient (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount)

/-- The effective allocation is finite, nonnegative and fits alongside the
    clamped glass share.  Both branches are discharged from A1. -/
theorem nativeMatchedDiffuseAllocation_budget (opaqueShare glass : Bits) (lambert : Bool) (lobeCount : Nat) :
    exponent (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) < 255 ∧
      0 ≤ value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) ∧
      value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) +
        value (Certified.clampUnitF32 glass) ≤ 1 := by
  unfold nativeMatchedDiffuseAllocation
  by_cases h : lambert = true ∧ lobeCount = 0
  · rw [ite_eq_left h]
    exact nativeOpaqueAllocation_budget opaqueShare glass
  · rw [ite_eq_right h]
    refine ⟨zero_bits_finite, ?_, ?_⟩
    · rw [zero_bits_value]
    · simpa [zero_bits_value] using (Certified.clampUnitF32_range glass).2.2

/-- The coefficient bound survives the exclusions: `pi * coefficient <=
    allocation`.  In particular the excluded case gives `pi * 0 <= 0`. -/
theorem nativeMatchedDiffuseCoefficient_bounds (opaqueShare glass : Bits) (lambert : Bool) (lobeCount : Nat) :
    exponent (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) < 255 ∧
      0 ≤ value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) ∧
      Real.pi * (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ) ≤
        (value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) : ℝ) := by
  obtain ⟨haf, h0, hbudget⟩ := nativeMatchedDiffuseAllocation_budget opaqueShare glass lambert lobeCount
  have hg0 : 0 ≤ value (Certified.clampUnitF32 glass) := (Certified.clampUnitF32_range glass).2.1
  have h1 : value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) ≤ 1 := by linarith
  simpa only [nativeMatchedDiffuseCoefficient] using
    (nativeLambertCoefficient_bounds
      (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount) haf h0 h1)

private theorem nativeLambertCoefficient_zero_bits : nativeLambertCoefficient (0 : Bits) = 0 := by
  decide +kernel

/-- An excluded configuration has exactly zero matched diffuse coefficient. -/
theorem nativeMatchedDiffuseCoefficient_zero_of_excluded (opaqueShare glass : Bits)
    (lambert : Bool) (lobeCount : Nat) (hExcl : ¬ (lambert = true ∧ lobeCount = 0)) :
    nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount = 0 := by
  unfold nativeMatchedDiffuseCoefficient nativeMatchedDiffuseAllocation
  rw [ite_eq_right hExcl]
  exact nativeLambertCoefficient_zero_bits

/-- **Totality.** For every diffuse model, lobe count and passive envelope, the
    cosine integral of the patched matched diffuse response plus the matched
    atom is at most one.  The proof does not case-split: excluded models are
    covered because their effective allocation (and hence coefficient) is zero,
    and the Lambert case is A1's `native_lambert_matched_outgoing_upper`.  The
    `passive` argument is the product of the projected color, attenuation and
    (unit) shape envelopes; only `passive <= 1` is required. -/
theorem nativeMatchedDiffuse_outgoing_upper (opaqueShare glass : Bits) (passive matchedEnergy : ℝ)
    (lambert : Bool) (lobeCount : Nat)
    (hp1 : passive ≤ 1)
    (hg : matchedEnergy ≤ (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)
      ∂Transport.outgoingCosineMeasure) + matchedEnergy ≤ 1 := by
  let allocation := nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount
  let coefficient := nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount
  obtain ⟨haf, halloc0, hbudget⟩ :=
    nativeMatchedDiffuseAllocation_budget opaqueShare glass lambert lobeCount
  have hg0 : 0 ≤ value (Certified.clampUnitF32 glass) :=
    (Certified.clampUnitF32_range glass).2.1
  obtain ⟨_, hcoef0, hcoef⟩ :=
    nativeMatchedDiffuseCoefficient_bounds opaqueShare glass lambert lobeCount
  have hconv : (∫ _ : ℝ × ℝ, passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)
      ∂Transport.outgoingCosineMeasure) =
      Real.pi * (passive *
        (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)) := by
    rw [integral_const, measureReal_def, Transport.outgoingCosineMeasure_univ,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  rw [hconv]
  have hcoef0R : (0 : ℝ) ≤
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ) := by
    exact_mod_cast hcoef0
  have hpass : Real.pi * (passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ)) ≤
      Real.pi * (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact mul_le_of_le_one_left hcoef0R hp1
  have hcoef_le_alloc : Real.pi *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass lambert lobeCount) : ℝ) ≤
      (value allocation : ℝ) := by
    simpa only [coefficient, allocation, nativeMatchedDiffuseCoefficient] using hcoef
  have hbudgetR : (value allocation : ℝ) + (value (Certified.clampUnitF32 glass) : ℝ) ≤ 1 := by
    exact_mod_cast hbudget
  linarith

/-! ## 2. Conservative EON binding and the explicit exclusion -/

/-- The ideal EON albedo (`EnergyEON.eon_albedo_le_one`) fits a passive
    per-channel envelope with an allocation.  The channel factor `env` is
    projected into `[0,1]`; it cannot amplify a bounded ideal albedo, and an
    allocation at least the ideal albedo absorbs the result. -/
theorem eon_passive_envelope_allocated (ρ σ θo env alloc : ℝ)
    (henv0 : 0 ≤ env) (henv1 : env ≤ 1) (halloc0 : 0 ≤ alloc)
    (hEON : eonSingleScatterAlbedo ρ σ θo + eonMultiScatterAlbedoIntegral ρ σ θo ≤ alloc) :
    env * (eonSingleScatterAlbedo ρ σ θo + eonMultiScatterAlbedoIntegral ρ σ θo) ≤ alloc := by
  exact (mul_le_mul_of_nonneg_left hEON henv0).trans (mul_le_of_le_one_left halloc0 henv1)

/-- Specialization of the EON binding to the ideal unit bound: the passive
    envelope of the full EON albedo is at most one. -/
theorem eon_ideal_unit_passive (ρ σ θo env : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 ≤ σ) (ho0 : 0 ≤ θo) (ho1 : θo < Real.pi / 2)
    (henv0 : 0 ≤ env) (henv1 : env ≤ 1) :
    env * (eonSingleScatterAlbedo ρ σ θo + eonMultiScatterAlbedoIntegral ρ σ θo) ≤ 1 := by
  exact eon_passive_envelope_allocated ρ σ θo env 1 henv0 henv1 (by norm_num)
    ((eon_albedo_le_one ρ σ θo hρ0 hρ1 hσ ho0 ho1).trans (by norm_num))

/-- **Exclusion theorem.** The native `eon_diffuse` branch is not certified in
    matched mode: `lambert = false` zeroes its allocation, so its integrated
    energy is zero and only the matched atom remains.

    MISSING PREMISE (deliberately NOT assumed): a per-channel bound
    `∫ eon_diffuse_channel <= passiveChannel * allocation`.  The native formula
    uses `st = (lv - nv*nl) / max(nv, nl)` and a clamped multiple-scatter
    denominator, which is not the ideal
    `eonSingleScatterAlbedo` / `eonMultiScatterAlbedoIntegral` split that the
    Mathlib/`EnergyEON*` theorems bound.  A numeric check of the enabled
    normalized-diffusion lobe reaches about 1.42, so an integrated unit bound
    is false on the full reference domain.  Rather than hide that gap, the
    certified matched domain excludes the EON branch outright. -/
theorem eon_native_matched_excluded (opaqueShare glass : Bits) (passive matchedEnergy : ℝ)
    (hp1 : passive ≤ 1)
    (hg : matchedEnergy ≤ (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeMatchedDiffuseCoefficient opaqueShare glass false 0) : ℝ)
      ∂Transport.outgoingCosineMeasure) + matchedEnergy ≤ 1 := by
  exact nativeMatchedDiffuse_outgoing_upper opaqueShare glass passive matchedEnergy false 0 hp1 hg

/-- The EON branch has zero matched coefficient, witnessed explicitly. -/
theorem eon_native_matched_coefficient_zero (opaqueShare glass : Bits) :
    nativeMatchedDiffuseCoefficient opaqueShare glass false 0 = 0 := by
  unfold nativeMatchedDiffuseCoefficient nativeMatchedDiffuseAllocation
  rw [ite_eq_right (by simp)]
  exact nativeLambertCoefficient_zero_bits

/-- Conditional EON composition.  If a native EON channel's cosine integral is
    bounded by `env * alloc` (the explicit, unproved premise) and the remaining
    atom fits `1 - alloc`, the channel plus atom stays within one.  This makes
    the gap visible instead of assuming it. -/
theorem eon_native_channel_conditional (ρ σ θo env alloc matchedEnergy : ℝ)
    (henv0 : 0 ≤ env) (henv1 : env ≤ 1) (halloc0 : 0 ≤ alloc)
    (hEONint : eonSingleScatterAlbedo ρ σ θo + eonMultiScatterAlbedoIntegral ρ σ θo ≤ alloc)
    (hmatched : matchedEnergy ≤ 1 - alloc) :
    env * (eonSingleScatterAlbedo ρ σ θo + eonMultiScatterAlbedoIntegral ρ σ θo) + matchedEnergy ≤ 1 := by
  have h := eon_passive_envelope_allocated ρ σ θo env alloc henv0 henv1 halloc0 hEONint
  linarith

/-! ## 3. Passive per-channel envelopes and the final addition tree -/

/-- A matched per-channel envelope: the seed color is already clamped into
    `[0,1]` and each subsequent native factor (subsurface mix, diffuse
    attenuation, etc.) is clamped and folded with binary32 multiplication in
    application order. -/
def passiveChannel (seed : Bits) (factors : List Bits) : Bits :=
  factors.foldl (fun x f => (mul x (Certified.clampUnitF32 f)).bits) seed

/-- A folded passive channel stays finite, nonnegative and at most one. -/
theorem passiveChannel_range (seed : Bits) (factors : List Bits)
    (hseed : exponent seed < 255 ∧ 0 ≤ value seed ∧ value seed ≤ 1) :
    exponent (passiveChannel seed factors) < 255 ∧
      0 ≤ value (passiveChannel seed factors) ∧ value (passiveChannel seed factors) ≤ 1 := by
  induction factors generalizing seed with
  | nil => exact hseed
  | cons f rest ih =>
      have hf := Certified.clampUnitF32_range f
      obtain ⟨hm, hm0, hmle⟩ := finite_passive_tint_mul seed (Certified.clampUnitF32 f)
        hseed.1 hf.1 hseed.2.1 hf.2.1 hf.2.2
      have hnext : passiveChannel seed (f :: rest) =
          passiveChannel (mul seed (Certified.clampUnitF32 f)).bits rest := by
        simp [passiveChannel]
      rw [hnext]
      exact ih _ ⟨hm, hm0, hmle.trans hseed.2.2⟩

/-- Multiplying two passive channels (color times attenuation) keeps the
    product passive. -/
theorem passiveChannel_mul_le_one (a b : Bits)
    (ha : exponent a < 255 ∧ 0 ≤ value a ∧ value a ≤ 1)
    (hb : exponent b < 255 ∧ 0 ≤ value b ∧ value b ≤ 1) :
    exponent (mul a b).bits < 255 ∧ 0 ≤ value (mul a b).bits ∧ value (mul a b).bits ≤ 1 := by
  obtain ⟨hf, h0, hle⟩ := finite_passive_tint_mul a b ha.1 hb.1 ha.2.1 hb.2.1 hb.2.2
  exact ⟨hf, h0, hle.trans ha.2.2⟩

/-- An explicit-lobe term is the product of a passive lobe color, its passive
    weight color and its passive weight.  The binary32 product stays passive. -/
theorem passiveLobeProduct_range (color weightColor weight : Bits)
    (hc : exponent color < 255 ∧ 0 ≤ value color ∧ value color ≤ 1)
    (hwc : exponent weightColor < 255 ∧ 0 ≤ value weightColor ∧ value weightColor ≤ 1)
    (hw : exponent weight < 255 ∧ 0 ≤ value weight ∧ value weight ≤ 1) :
    exponent (mul (mul color weightColor).bits weight).bits < 255 ∧
      0 ≤ value (mul (mul color weightColor).bits weight).bits ∧
      value (mul (mul color weightColor).bits weight).bits ≤ 1 := by
  obtain ⟨h1f, h10, h1le⟩ := finite_passive_tint_mul color weightColor
    hc.1 hwc.1 hc.2.1 hwc.2.1 hwc.2.2
  have h1 : exponent (mul color weightColor).bits < 255 ∧
      0 ≤ value (mul color weightColor).bits ∧ value (mul color weightColor).bits ≤ 1 :=
    ⟨h1f, h10, h1le.trans hc.2.2⟩
  obtain ⟨h2f, h20, h2le⟩ := finite_passive_tint_mul (mul color weightColor).bits weight
    h1.1 hw.1 h1.2.1 hw.2.1 hw.2.2
  exact ⟨h2f, h20, h2le.trans h1.2.2⟩

/-- Any per-channel matched diffuse response bounded by its effective
    allocation is at most one. -/
theorem matched_diffuse_channel_budget (opaqueShare glass : Bits) (lambert : Bool) (lobeCount : Nat)
    (channel : Bits)
    (hch : value channel ≤ value (nativeMatchedDiffuseAllocation opaqueShare glass lambert lobeCount)) :
    value channel ≤ 1 := by
  obtain ⟨_, _, hbudget⟩ := nativeMatchedDiffuseAllocation_budget opaqueShare glass lambert lobeCount
  have hg0 : 0 ≤ value (Certified.clampUnitF32 glass) := (Certified.clampUnitF32_range glass).2.1
  exact hch.trans (by linarith)

/-- The matched diffuse channel and the other three reflected lobes feed the
    final addition tree `(diffuse + specular) + (sheen + coat)` of
    `AlbedoGuardedReserve`.  If each channel is bounded by its passive
    allocation and the allocations leave the two rounding half-ULPs, the tree
    is at most one. -/
theorem matched_lobes_final_unit (d s h c : Bits) (ad as ah ac : Rat)
    (hdf : exponent d < 255) (hsf : exponent s < 255)
    (hhf : exponent h < 255) (hcf : exponent c < 255)
    (hd0 : 0 ≤ value d) (hs0 : 0 ≤ value s) (hh0 : 0 ≤ value h) (hc0 : 0 ≤ value c)
    (hdle : value d ≤ ad) (hsle : value s ≤ as) (hhle : value h ≤ ah) (hcle : value c ≤ ac)
    (hbudget : ad + as + ah + ac ≤ 1 - 2 * pow2 (-24)) :
    value (add (add d s).bits (add h c).bits).bits ≤ 1 := by
  apply (add_reflected_material_unit d s h c hdf hsf hhf hcf hd0 hs0 hh0 hc0 ?_).2.2
  linarith

/-! ## 4. Coat / sheen / graph-layer attenuation -/

/-- The existing OpenPBR coat attenuation theorem already gives a passive
    per-channel factor whenever coat color and weight are passive. -/
theorem coat_attenuation_passive (coatColor coatWeight : ℝ)
    (hc0 : 0 ≤ coatColor) (hc1 : coatColor ≤ 1)
    (hw0 : 0 ≤ coatWeight) (hw1 : coatWeight ≤ 1) :
    0 ≤ openPbrCoatAttenuation coatColor coatWeight ∧
      openPbrCoatAttenuation coatColor coatWeight ≤ 1 :=
  openPbrCoatAttenuation_unit_range coatColor coatWeight hc0 hc1 hw0 hw1

/-- OpenPBR's coat k-coefficient is passive for a physical coat IOR. -/
theorem coat_kcoat_passive (coatIor : ℝ) (hIor : 1 ≤ coatIor) :
    0 ≤ openPbrCoatKcoat coatIor ∧ openPbrCoatKcoat coatIor ≤ 1 := by
  obtain ⟨h0, h1⟩ := openPbrCoatKcoat_unit_bounds coatIor hIor
  exact ⟨h0, h1.le⟩

/-- The OpenPBR base-darkening factor below a passive coat is passive. -/
theorem coat_base_darkening_passive (coatIor baseAlbedo : ℝ)
    (hIor : 1 ≤ coatIor) (hb0 : 0 ≤ baseAlbedo) (hb1 : baseAlbedo ≤ 1) :
    0 ≤ openPbrBaseDarkening (openPbrCoatKcoat coatIor) baseAlbedo ∧
      openPbrBaseDarkening (openPbrCoatKcoat coatIor) baseAlbedo ≤ 1 := by
  have hk := openPbrCoatKcoat_unit_bounds coatIor hIor
  exact openPbrBaseDarkening_unit_range (openPbrCoatKcoat coatIor) baseAlbedo hk.1 hk.2 hb0 hb1

/-- A passive rounded coat/sheen/graph-layer factor cannot increase a matched
    channel; this is the binary32 counterpart of the OpenPBR passivity results. -/
theorem passive_layer_mul_le (channel attenuation : Bits)
    (hch : exponent channel < 255 ∧ 0 ≤ value channel ∧ value channel ≤ 1)
    (hatt : exponent attenuation < 255 ∧ 0 ≤ value attenuation ∧ value attenuation ≤ 1) :
    exponent (mul channel attenuation).bits < 255 ∧
      0 ≤ value (mul channel attenuation).bits ∧ value (mul channel attenuation).bits ≤ 1 :=
  passiveChannel_mul_le_one channel attenuation hch hatt

/-- Coat/sheen/graph layers compose by the existing integrated-budget layer
    theorem: if the top layer and the base layer are individually certified,
    so is the stack, and each channel's reflection energy is at most one. -/
theorem graph_layer_stack_energy_le_one {S : Type} [MeasurableSpace S] (μ : MeasureTheory.Measure S)
    (top base : Bsdf S) (ht : IntegratedBsdfBudget μ top) (hb : IntegratedBsdfBudget μ base) (i : Fin 3) :
    directionalEnergy μ (fun q => (layerBsdf top base).response q i) ≤ 1 :=
  (IntegratedBsdfBudget.layer ht hb).energy_le_one i

/-- Conditional coat-over-matched-diffuse composition.  The top layer must
    satisfy the OpenPBR integrated budget (which holds when its coat attenuation
    and weight are passive) and the matched diffuse base must satisfy its
    allocation budget; under those explicit premises the stack is energy-safe. -/
theorem coat_over_matched_diffuse_budget {S : Type} [MeasurableSpace S] (μ : MeasureTheory.Measure S)
    (coat base : Bsdf S) (hcoat : IntegratedBsdfBudget μ coat) (hbase : IntegratedBsdfBudget μ base) :
    IntegratedBsdfBudget μ (layerBsdf coat base) :=
  IntegratedBsdfBudget.layer hcoat hbase

end MtlxSpec.AlbedoTableCert
