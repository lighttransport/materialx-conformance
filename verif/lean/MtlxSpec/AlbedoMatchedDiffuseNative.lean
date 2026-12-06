import MtlxSpec.AlbedoGuardedReserve
import MtlxSpec.Ndf24CosFinite

/-! Native matched-index diffuse allocation.

The guarded reserve theorem spends an opaqueShare allocation and the matched glass
atom inside the unit material budget.  This module binds that budget to the
binary32 schedule used by the LightRT conservative matched path:

* the opaqueShare cap is one predecessor of `1 - glass`, so subnormal glass cannot
  round the complement back to one;
* the Lambert coefficient is the rounded `allocation * 1/pi`, stepped down once
  when nearest rounding exceeds the exact product.

The response theorem is the scalar model of the native Lambert evaluator: a
passive color/attenuation envelope times the guarded coefficient integrates to
at most the opaqueShare allocation, and the matched atom then fits in one. -/

namespace MtlxSpec.AlbedoTableCert
open Binary32 MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem zero_bits_finite : exponent (0 : Bits) < 255 := by decide +kernel
private theorem zero_bits_value : value (0 : Bits) = 0 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]

private theorem nearestMagnitude_unit_lt_max (q : Rat) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    nearestMagnitude q < maxFinite := by
  apply lt_of_le_of_ne (nearestMagnitude_le_max q h0)
  intro heq
  have hval : magnitudeRat 0x3f800000 = 1 := by decide +kernel
  have hle := nearestMagnitude_le_representable q h0 0x3f800000
    (by decide +kernel) (hval ▸ h1)
  rw [heq] at hle
  exact (not_le_of_gt (by decide +kernel : magnitudeRat 0x3f800000 < magnitudeRat maxFinite)) hle

private theorem unit_overflow_bound (q : Rat) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |q| < magnitudeRat maxFinite + pow2 103 := by
  rw [abs_of_nonneg h0]
  exact h1.trans_lt (by decide +kernel)

private theorem roundRat_unit_finite (q : Rat) (nz : Bool) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    exponent (roundRat q nz).bits < 255 := by
  exact (Certified.roundRat_between q nz 0 oneBits zero_bits_finite (by decide +kernel)
    (by rw [zero_bits_value]; exact h0)
    (by rw [oneBits_value]; exact h1)).1

private theorem nextDown_round_unit_finite (q : Rat) (nz : Bool) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    exponent (nextDown (roundRat q nz).bits) < 255 := by
  have hf := unit_overflow_bound q h0 h1
  have hm := nearestMagnitude_unit_lt_max q h0 h1
  rw [roundRat_bits_of_abs q nz hf]
  exact (neighbors_finite (if q = 0 then nz else decide (q < 0))
    (nearestMagnitude |q|) (by simpa only [abs_of_nonneg h0] using hm)).1

private theorem nextDown_round_le (q : Rat) (nz : Bool) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    value (nextDown (roundRat q nz).bits) ≤ q := by
  exact (roundRat_neighbors q nz (unit_overflow_bound q h0 h1)
    (by simpa only [abs_of_nonneg h0] using nearestMagnitude_unit_lt_max q h0 h1)).1

private theorem roundRat_unit_nonneg (q : Rat) (nz : Bool) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ value (roundRat q nz).bits :=
  (roundRat_unit_interval q h0 h1 nz).1

private theorem roundRat_unit_le_one (q : Rat) (nz : Bool) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    value (roundRat q nz).bits ≤ 1 :=
  (roundRat_unit_interval q h0 h1 nz).2

/-- Binary32 core of the native opaqueShare cap.  The complement is rounded, then
one predecessor is taken whenever the glass weight is positive. -/
def nativeOpaqueCapCore (g : Bits) : Bits :=
  let remainder := (sub oneBits g).bits
  if value g = 0 then remainder
  else
    let stepped := nextDown remainder
    if value stepped < 0 then 0 else stepped

/-- The opaqueShare cap used by the conservative matched path. -/
def nativeOpaqueCap (glass : Bits) : Bits :=
  nativeOpaqueCapCore (Certified.clampUnitF32 glass)

theorem nativeOpaqueCapCore_bounds (g : Bits) (hgf : exponent g < 255)
    (hg0 : 0 ≤ value g) (hg1 : value g ≤ 1) :
    exponent (nativeOpaqueCapCore g) < 255 ∧
      0 ≤ value (nativeOpaqueCapCore g) ∧
      value (nativeOpaqueCapCore g) ≤ 1 - value g := by
  let q := 1 - value g
  let nz := sign oneBits && sign (negate g)
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hone : exponent oneBits < 255 := by decide +kernel
  have hround : (sub oneBits g).bits = (roundRat q nz).bits := by
    rw [Certified.sub_of_finite_round oneBits g hone hgf]
    have hqeq : value oneBits - value g = q := by rw [oneBits_value]
    rw [hqeq]
  have hremFin : exponent (sub oneBits g).bits < 255 := by
    rw [hround]
    exact roundRat_unit_finite q nz hq0 hq1
  have hstepFin : exponent (nextDown (sub oneBits g).bits) < 255 := by
    rw [hround]
    exact nextDown_round_unit_finite q nz hq0 hq1
  have hstepLe : value (nextDown (sub oneBits g).bits) ≤ q := by
    rw [hround]
    exact nextDown_round_le q nz hq0 hq1
  unfold nativeOpaqueCapCore
  by_cases hzero : value g = 0
  · rw [if_pos hzero]
    have hq1' : q = 1 := by dsimp [q]; rw [hzero]; norm_num
    have hval : value (sub oneBits g).bits = 1 := by
      rw [hround, hq1']
      simpa only [oneBits_value] using
        (Certified.roundRat_representable_value oneBits hone nz).2
    exact ⟨hremFin, by rw [hval]; norm_num, by rw [hval, hzero]; norm_num⟩
  · rw [if_neg hzero]
    dsimp only
    by_cases hneg : value (nextDown (sub oneBits g).bits) < 0
    · rw [if_pos hneg]
      refine ⟨zero_bits_finite, ?_, ?_⟩
      · rw [zero_bits_value]
      · rw [zero_bits_value]
        exact hq0
    · rw [if_neg hneg]
      exact ⟨hstepFin, le_of_not_gt hneg, hstepLe⟩

theorem nativeOpaqueCap_bounds (glass : Bits) :
    exponent (nativeOpaqueCap glass) < 255 ∧
      0 ≤ value (nativeOpaqueCap glass) ∧
      value (nativeOpaqueCap glass) ≤ 1 - value (Certified.clampUnitF32 glass) := by
  obtain ⟨hf, h0, h1⟩ := Certified.clampUnitF32_range glass
  simpa only [nativeOpaqueCap] using nativeOpaqueCapCore_bounds (Certified.clampUnitF32 glass) hf h0 h1

/-- Native guarded opaque allocation: the passive opaque share capped by the
native predecessor. -/
def nativeOpaqueAllocation (opaqueShare glass : Bits) : Bits :=
  let o := Certified.clampUnitF32 opaqueShare
  let cap := nativeOpaqueCap glass
  if value o ≤ value cap then o else cap

theorem nativeOpaqueAllocation_budget (opaqueShare glass : Bits) :
    exponent (nativeOpaqueAllocation opaqueShare glass) < 255 ∧
      0 ≤ value (nativeOpaqueAllocation opaqueShare glass) ∧
      value (nativeOpaqueAllocation opaqueShare glass) +
        value (Certified.clampUnitF32 glass) ≤ 1 := by
  obtain ⟨hof, ho0, _⟩ := Certified.clampUnitF32_range opaqueShare
  obtain ⟨hcf, hc0, hc1⟩ := nativeOpaqueCap_bounds glass
  have hg0 : 0 ≤ value (Certified.clampUnitF32 glass) :=
    (Certified.clampUnitF32_range glass).2.1
  unfold nativeOpaqueAllocation
  by_cases hle : value (Certified.clampUnitF32 opaqueShare) ≤ value (nativeOpaqueCap glass)
  · rw [if_pos hle]
    refine ⟨hof, ho0, ?_⟩
    have hcap : value (Certified.clampUnitF32 opaqueShare) ≤
        1 - value (Certified.clampUnitF32 glass) := hle.trans hc1
    linarith
  · rw [if_neg hle]
    refine ⟨hcf, hc0, ?_⟩
    linarith

/-- Native Lambert coefficient: rounded allocation times reciprocal pi, stepped
down once when nearest rounding exceeds the exact product. -/
def nativeLambertCoefficient (allocation : Bits) : Bits :=
  let q := value allocation * value nativeLambertInvPi
  let rounded := (mul allocation nativeLambertInvPi).bits
  if q < value rounded then
    let stepped := nextDown rounded
    if value stepped < 0 then 0 else stepped
  else rounded

private theorem nativeLambertInvPi_pi_le_one :
    Real.pi * (value nativeLambertInvPi : ℝ) ≤ 1 := by
  have hinv : (value nativeLambertInvPi : ℝ) = 10680707 / 33554432 := by
    rw [show value nativeLambertInvPi = 10680707 / 33554432 by decide +kernel]
    norm_num
  rw [hinv]
  linarith [Real.pi_lt_d20]

theorem nativeLambertCoefficient_bounds (allocation : Bits)
    (haf : exponent allocation < 255)
    (h0 : 0 ≤ value allocation) (h1 : value allocation ≤ 1) :
    exponent (nativeLambertCoefficient allocation) < 255 ∧
      0 ≤ value (nativeLambertCoefficient allocation) ∧
      Real.pi * (value (nativeLambertCoefficient allocation) : ℝ) ≤
        (value allocation : ℝ) := by
  let q := value allocation * value nativeLambertInvPi
  let nz := sign allocation != sign nativeLambertInvPi
  have hinv0 : 0 ≤ value nativeLambertInvPi := by decide +kernel
  have hinv1 : value nativeLambertInvPi ≤ 1 := by decide +kernel
  have hinvFin : exponent nativeLambertInvPi < 255 := by decide +kernel
  have hq0 : 0 ≤ q := mul_nonneg h0 hinv0
  have hq1 : q ≤ 1 := by
    calc
      q ≤ value allocation * 1 := mul_le_mul_of_nonneg_left hinv1 h0
      _ ≤ 1 := by simpa using h1
  have hmul : (mul allocation nativeLambertInvPi).bits = (roundRat q nz).bits := by
    rw [mul_of_finite allocation nativeLambertInvPi haf hinvFin]
  have hroundFin : exponent (mul allocation nativeLambertInvPi).bits < 255 := by
    rw [hmul]
    exact roundRat_unit_finite q nz hq0 hq1
  have hstepFin : exponent (nextDown (mul allocation nativeLambertInvPi).bits) < 255 := by
    rw [hmul]
    exact nextDown_round_unit_finite q nz hq0 hq1
  have hstepLe : value (nextDown (mul allocation nativeLambertInvPi).bits) ≤ q := by
    rw [hmul]
    exact nextDown_round_le q nz hq0 hq1
  have hround0 : 0 ≤ value (mul allocation nativeLambertInvPi).bits := by
    rw [hmul]
    exact roundRat_unit_nonneg q nz hq0 hq1
  unfold nativeLambertCoefficient
  by_cases hlt : q < value (mul allocation nativeLambertInvPi).bits
  · rw [if_pos hlt]
    dsimp only
    by_cases hneg : value (nextDown (mul allocation nativeLambertInvPi).bits) < 0
    · rw [if_pos hneg]
      refine ⟨zero_bits_finite, ?_, ?_⟩
      · rw [zero_bits_value]
      · rw [zero_bits_value]
        simp only [Rat.cast_zero, mul_zero]
        exact_mod_cast h0
    · rw [if_neg hneg]
      refine ⟨hstepFin, le_of_not_gt hneg, ?_⟩
      have hstepR : (value (nextDown (mul allocation nativeLambertInvPi).bits) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast hstepLe
      have hqR : (q : ℝ) = (value allocation : ℝ) * (value nativeLambertInvPi : ℝ) := by
        dsimp [q]; push_cast; ring
      have h0R : (0 : ℝ) ≤ (value allocation : ℝ) := by exact_mod_cast h0
      calc
        Real.pi * (value (nextDown (mul allocation nativeLambertInvPi).bits) : ℝ)
            ≤ Real.pi * (q : ℝ) := mul_le_mul_of_nonneg_left hstepR Real.pi_pos.le
        _ = (Real.pi * (value nativeLambertInvPi : ℝ)) * (value allocation : ℝ) := by
            rw [hqR]; ring
        _ ≤ (value allocation : ℝ) := by
            simpa using mul_le_mul_of_nonneg_right nativeLambertInvPi_pi_le_one h0R
  · rw [if_neg hlt]
    refine ⟨hroundFin, hround0, ?_⟩
    have hle : value (mul allocation nativeLambertInvPi).bits ≤ q := le_of_not_gt hlt
    have hleR : (value (mul allocation nativeLambertInvPi).bits : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast hle
    have hqR : (q : ℝ) = (value allocation : ℝ) * (value nativeLambertInvPi : ℝ) := by
      dsimp [q]; push_cast; ring
    have h0R : (0 : ℝ) ≤ (value allocation : ℝ) := by exact_mod_cast h0
    calc
      Real.pi * (value (mul allocation nativeLambertInvPi).bits : ℝ)
          ≤ Real.pi * (q : ℝ) := mul_le_mul_of_nonneg_left hleR Real.pi_pos.le
      _ = (Real.pi * (value nativeLambertInvPi : ℝ)) * (value allocation : ℝ) := by
          rw [hqR]; ring
      _ ≤ (value allocation : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right nativeLambertInvPi_pi_le_one h0R

/-- The subnormal allocation example matches the native predecessor cap. -/
theorem nativeOpaqueAllocation_subnormal :
    nativeOpaqueAllocation oneBits 1 = 0x3f7fffff := by
  decide +kernel

/-- The native coefficient schedule agrees with the abstract guarded
coefficient on the subnormal allocation example. -/
theorem nativeLambertCoefficient_subnormal_matches_guarded :
    nativeLambertCoefficient (nativeOpaqueAllocation oneBits 1) =
      guardedLambertCoefficient oneBits 1 := by
  decide +kernel

/-- Zero glass weight leaves the full opaque budget available. -/
theorem nativeOpaqueAllocation_zero :
    nativeOpaqueAllocation oneBits 0 = oneBits := by
  decide +kernel

/-- Matched Lambert response integral.  `passive` is the product of the
per-channel color, the passive attenuation envelope, and the Lambert shape
factor; for plain Lambert it is one.  The integral uses the outgoing cosine
measure, whose total mass is `pi`. -/
theorem native_lambert_matched_outgoing_upper (opaqueShare glass : Bits) (passive matchedEnergy : ℝ)
    (hp1 : passive ≤ 1)
    (hg : matchedEnergy ≤ (value (Certified.clampUnitF32 glass) : ℝ)) :
    (∫ _ : ℝ × ℝ, passive *
      (value (nativeLambertCoefficient (nativeOpaqueAllocation opaqueShare glass)) : ℝ)
      ∂Transport.outgoingCosineMeasure) + matchedEnergy ≤ 1 := by
  let allocation := nativeOpaqueAllocation opaqueShare glass
  obtain ⟨haf, halloc0, hbudget⟩ := nativeOpaqueAllocation_budget opaqueShare glass
  have hg0 : 0 ≤ value (Certified.clampUnitF32 glass) :=
    (Certified.clampUnitF32_range glass).2.1
  obtain ⟨_, hcoef0, hcoef⟩ :=
    nativeLambertCoefficient_bounds allocation haf halloc0 (by linarith)
  have hconv : (∫ _ : ℝ × ℝ, passive *
      (value (nativeLambertCoefficient allocation) : ℝ)
      ∂Transport.outgoingCosineMeasure) =
      Real.pi * (passive * (value (nativeLambertCoefficient allocation) : ℝ)) := by
    rw [integral_const, measureReal_def, Transport.outgoingCosineMeasure_univ,
      ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]
  rw [hconv]
  have hpass : Real.pi * (passive * (value (nativeLambertCoefficient allocation) : ℝ)) ≤
      Real.pi * (value (nativeLambertCoefficient allocation) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact mul_le_of_le_one_left (by exact_mod_cast hcoef0) hp1
  have hbudgetR : (value allocation : ℝ) + (value (Certified.clampUnitF32 glass) : ℝ) ≤ 1 := by
    exact_mod_cast hbudget
  linarith

end MtlxSpec.AlbedoTableCert
