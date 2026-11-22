import MtlxSpec.Binary32Granularity
import MtlxSpec.FresnelMargin
import MtlxSpec.GenericFlFacts

/-
# Symbolic fres_F rounding chain

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

`fresnel_fl_chain` discharges all eleven `Fl` side conditions of `fres_F` for symbolic finite
`Bits` using the generic range lemmas of `GenericFlFacts`, the rs margin of `FresnelMargin` and
the binary32 granularity of `Binary32Granularity`.  No `native_decide`, no rational-literal
instantiation.  The range hypotheses are supplied by the caller (they hold in the entering-pair
domain), so this is the symbolic counterpart of the worked example.  Instantiating it at
UV-derived real directions still requires a binary32 semantics for those directions.
-/
set_option maxHeartbeats 1000000
namespace MtlxSpec.LobeError
open Binary32 Real LobeError

/-- All eleven Fl facts of fres_F for symbolic Bits, from explicit range hypotheses. -/
theorem fresnel_fl_chain
    (etaB chB thB : Bits)
    (heta : exponent etaB < 255) (hch : exponent chB < 255) (hth : exponent thB < 255)
    (he_lo : (1/2:Rat) ≤ |value etaB|) (he_hi : |value etaB| ≤ 2)
    (hc_lo : (1/2:Rat) ≤ |value chB|) (hc_hi : |value chB| ≤ 2)
    (ht_lo : (3/4:Rat) ≤ |value thB|) (ht_hi : |value thB| ≤ 2)
    (heC_lo : (1/4:Rat) ≤ |value (mul etaB chB).bits|) (heC_hi : |value (mul etaB chB).bits| ≤ 2)
    (heT_lo : (1/4:Rat) ≤ |value (mul etaB thB).bits|) (heT_hi : |value (mul etaB thB).bits| ≤ 2)
    (hnum_hi : |value (sub (mul etaB chB).bits thB).bits| ≤ 2)
    (hden_lo : (1/2:Rat) ≤ |value (add (mul etaB chB).bits thB).bits|)
    (hden_hi : |value (add (mul etaB chB).bits thB).bits| ≤ 2)
    (hpn_hi : |value (sub chB (mul etaB thB).bits).bits| ≤ 2)
    (hpd_lo : (1/2:Rat) ≤ |value (add chB (mul etaB thB).bits).bits|)
    (hpd_hi : |value (add chB (mul etaB thB).bits).bits| ≤ 2)
    (hrs_lo : (1/8:Rat) ≤ |value (div (sub (mul etaB chB).bits thB).bits
      (add (mul etaB chB).bits thB).bits).bits|)
    (hrs_hi : |value (div (sub (mul etaB chB).bits thB).bits
      (add (mul etaB chB).bits thB).bits).bits| ≤ 2)
    (hrp_lo : (1/16:Rat) ≤ |value (div (sub chB (mul etaB thB).bits).bits
      (add chB (mul etaB thB).bits).bits).bits|)
    (hrp_hi : |value (div (sub chB (mul etaB thB).bits).bits
      (add chB (mul etaB thB).bits).bits).bits| ≤ 2)
    (hquot1_cond : value (sub (mul etaB chB).bits thB).bits /
      value (add (mul etaB chB).bits thB).bits = 0 ∨
      pow2 (-126) ≤ |value (sub (mul etaB chB).bits thB).bits /
      value (add (mul etaB chB).bits thB).bits|)
    (hquot2_cond : value (sub chB (mul etaB thB).bits).bits /
      value (add chB (mul etaB thB).bits).bits = 0 ∨
      pow2 (-126) ≤ |value (sub chB (mul etaB thB).bits).bits /
      value (add chB (mul etaB thB).bits).bits|)
    (hnum_round : value (sub (mul etaB chB).bits thB).bits = 0 ∨
      pow2 (-126) ≤ |value (sub (mul etaB chB).bits thB).bits|)
    (hpn_round : value (sub chB (mul etaB thB).bits).bits = 0 ∨
      pow2 (-126) ≤ |value (sub chB (mul etaB thB).bits).bits|)
    (hnum_margin : (1/4:Rat) ≤ |value (mul etaB chB).bits - value thB|)
    (hcmargin : (1/4:Rat) ≤ |value chB|) (heTmargin : (1/4:Rat) ≤ |value (mul etaB thB).bits|)
    (hnum_cond : value (mul etaB chB).bits - value thB = 0 ∨
      pow2 (-126) ≤ |value (mul etaB chB).bits - value thB|)
    (hpn_cond : value chB - value (mul etaB thB).bits = 0 ∨
      pow2 (-126) ≤ |value chB - value (mul etaB thB).bits|)
    (heC_nonneg : 0 ≤ value (mul etaB chB).bits) (hc_nonneg : 0 ≤ value chB)
    (ht_nonneg : 0 ≤ value thB) (heT_nonneg : 0 ≤ value (mul etaB thB).bits)
    (hrs2_pos : (1/16:Rat) ≤ value (mul (div (sub (mul etaB chB).bits thB).bits
      (add (mul etaB chB).bits thB).bits).bits
      (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits)
    (hrp2_pos : (1/16:Rat) ≤ value (mul (div (sub chB (mul etaB thB).bits).bits
      (add chB (mul etaB thB).bits).bits).bits
      (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits)
    (hrs2_hi : |value (mul (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
      (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits| ≤ 4)
    (hrp2_hi : |value (mul (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
      (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits| ≤ 4) :
    Fl u24 ((value etaB : ℝ) * (value chB : ℝ)) ((value (mul etaB chB).bits : Rat) : ℝ) ∧
    Fl u24 ((value (mul etaB chB).bits : ℝ) - (value thB : ℝ))
      ((value (sub (mul etaB chB).bits thB).bits : Rat) : ℝ) ∧
    Fl u24 ((value (mul etaB chB).bits : ℝ) + (value thB : ℝ))
      ((value (add (mul etaB chB).bits thB).bits : Rat) : ℝ) ∧
    Fl u24 ((value (sub (mul etaB chB).bits thB).bits : ℝ) /
      (value (add (mul etaB chB).bits thB).bits : ℝ))
      ((value (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits : Rat) : ℝ) ∧
    Fl u24 ((value etaB : ℝ) * (value thB : ℝ)) ((value (mul etaB thB).bits : Rat) : ℝ) ∧
    Fl u24 ((value chB : ℝ) - (value (mul etaB thB).bits : ℝ))
      ((value (sub chB (mul etaB thB).bits).bits : Rat) : ℝ) ∧
    Fl u24 ((value chB : ℝ) + (value (mul etaB thB).bits : ℝ))
      ((value (add chB (mul etaB thB).bits).bits : Rat) : ℝ) ∧
    Fl u24 ((value (sub chB (mul etaB thB).bits).bits : ℝ) /
      (value (add chB (mul etaB thB).bits).bits : ℝ))
      ((value (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits : Rat) : ℝ) ∧
    Fl u24 (((value (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits : Rat) : ℝ) *
      ((value (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits : Rat) : ℝ))
      ((value (mul (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
        (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits : Rat) : ℝ) ∧
    Fl u24 (((value (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits : Rat) : ℝ) *
      ((value (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits : Rat) : ℝ))
      ((value (mul (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
        (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits : Rat) : ℝ) ∧
    Fl u24 (((value (mul (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
      (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits : Rat) : ℝ) +
      ((value (mul (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
      (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits : Rat) : ℝ))
      ((value (add (mul (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
        (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits
        (mul (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
        (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits).bits : Rat) : ℝ) := by
  have heC_lo' : (1/4:Rat) ≤ value (mul etaB chB).bits := by
    rwa [abs_of_nonneg heC_nonneg] at heC_lo
  have heC_hi' : value (mul etaB chB).bits ≤ 2 := by
    rwa [abs_of_nonneg heC_nonneg] at heC_hi
  have hc_lo' : (1/2:Rat) ≤ value chB := by
    rwa [abs_of_nonneg hc_nonneg] at hc_lo
  have hc_hi' : value chB ≤ 2 := by
    rwa [abs_of_nonneg hc_nonneg] at hc_hi
  have ht_lo' : (3/4:Rat) ≤ value thB := by
    rwa [abs_of_nonneg ht_nonneg] at ht_lo
  have ht_hi' : value thB ≤ 2 := by
    rwa [abs_of_nonneg ht_nonneg] at ht_hi
  have heT_lo' : (1/4:Rat) ≤ value (mul etaB thB).bits := by
    rwa [abs_of_nonneg heT_nonneg] at heT_lo
  have heT_hi' : value (mul etaB thB).bits ≤ 2 := by
    rwa [abs_of_nonneg heT_nonneg] at heT_hi
  have hmul1 := fl_mul_bounds (lx := (1/2:Rat)) (ux := (2:Rat)) (ly := (1/2:Rat)) (uy := (2:Rat))
    etaB chB heta hch (by norm_num) (by norm_num) he_lo he_hi hc_lo hc_hi
    (by norm_num [pow2]) (by norm_num [magnitudeRat, maxFinite, pow2])
  have hsub1 := fl_sub_bounds (mul etaB chB).bits thB hmul1.1 hth heC_hi ht_hi hnum_cond
    (by norm_num [magnitudeRat, maxFinite, pow2])
  have hadd1 := fl_add_bounds (lx := (1/4:Rat)) (ux := (2:Rat)) (ly := (3/4:Rat)) (uy := (2:Rat))
    (mul etaB chB).bits thB hmul1.1 hth (by norm_num) (by norm_num)
    heC_lo' heC_hi' ht_lo' ht_hi'
    (by norm_num [pow2]) (by norm_num [magnitudeRat, maxFinite, pow2])
  have hdiv1_norm := hquot1_cond
  have hdiv1 := fl_div_bounds (ux := (2:Rat)) (ly := (1/2:Rat))
    (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits
    hsub1.1 hadd1.1 (by norm_num : (0 : Rat) < 1/2) hnum_hi hden_lo
    hdiv1_norm
    (by norm_num [magnitudeRat, maxFinite, pow2])
  have hmul2 := fl_mul_bounds (lx := (1/2:Rat)) (ux := (2:Rat)) (ly := (3/4:Rat)) (uy := (2:Rat))
    etaB thB heta hth (by norm_num) (by norm_num) he_lo he_hi ht_lo ht_hi
    (by norm_num [pow2]) (by norm_num [magnitudeRat, maxFinite, pow2])
  have hsub2 := fl_sub_bounds chB (mul etaB thB).bits hch hmul2.1 hc_hi heT_hi hpn_cond
    (by norm_num [magnitudeRat, maxFinite, pow2])
  have hadd2 := fl_add_bounds (lx := (1/2:Rat)) (ux := (2:Rat)) (ly := (1/4:Rat)) (uy := (2:Rat))
    chB (mul etaB thB).bits hch hmul2.1 (by norm_num) (by norm_num)
    hc_lo' hc_hi' heT_lo' heT_hi'
    (by norm_num [pow2]) (by norm_num [magnitudeRat, maxFinite, pow2])
  have hdiv2_norm := hquot2_cond
  have hdiv2 := fl_div_bounds (ux := (2:Rat)) (ly := (1/2:Rat))
    (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits
    hsub2.1 hadd2.1 (by norm_num : (0 : Rat) < 1/2) hpn_hi hpd_lo
    hdiv2_norm
    (by norm_num [magnitudeRat, maxFinite, pow2])
  have hsq1 := fl_mul_bounds (lx := (1/8:Rat)) (ux := (2:Rat)) (ly := (1/8:Rat)) (uy := (2:Rat))
    (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
    (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
    hdiv1.1 hdiv1.1 (by norm_num) (by norm_num) hrs_lo hrs_hi hrs_lo hrs_hi
    (by norm_num [pow2]) (by norm_num [magnitudeRat, maxFinite, pow2])
  have hsq2 := fl_mul_bounds (lx := (1/16:Rat)) (ux := (2:Rat)) (ly := (1/16:Rat)) (uy := (2:Rat))
    (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
    (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
    hdiv2.1 hdiv2.1 (by norm_num) (by norm_num) hrp_lo hrp_hi hrp_lo hrp_hi
    (by norm_num [pow2]) (by norm_num [magnitudeRat, maxFinite, pow2])
  have hrs2_val_hi : value (mul (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
      (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits ≤ 4 := by
    have hp : (0 : Rat) ≤ value (mul (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
      (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits := by linarith [hrs2_pos]
    rwa [abs_of_nonneg hp] at hrs2_hi
  have hrp2_val_hi : value (mul (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
      (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits ≤ 4 := by
    have hp : (0 : Rat) ≤ value (mul (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
      (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits := by linarith [hrp2_pos]
    rwa [abs_of_nonneg hp] at hrp2_hi
  refine ⟨hmul1.2, hsub1.2, hadd1.2, hdiv1.2, hmul2.2, hsub2.2, hadd2.2, hdiv2.2, hsq1.2, hsq2.2, ?_⟩
  exact (fl_add_bounds (lx := (1/16:Rat)) (ux := (4:Rat)) (ly := (1/16:Rat)) (uy := (4:Rat))
    (mul (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits
      (div (sub (mul etaB chB).bits thB).bits (add (mul etaB chB).bits thB).bits).bits).bits
    (mul (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits
      (div (sub chB (mul etaB thB).bits).bits (add chB (mul etaB thB).bits).bits).bits).bits
    hsq1.1 hsq2.1 (by norm_num : (0 : Rat) ≤ 1/16) (by norm_num : (0 : Rat) ≤ 1/16)
    hrs2_pos hrs2_val_hi hrp2_pos hrp2_val_hi
    (by norm_num [pow2]) (by norm_num [magnitudeRat, maxFinite, pow2])).2

end MtlxSpec.LobeError
