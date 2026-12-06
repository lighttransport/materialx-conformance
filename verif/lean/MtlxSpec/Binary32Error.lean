import MtlxSpec.Binary32Encoding

namespace MtlxSpec.Binary32

/-- Normal-binade half-ULP is bounded by unit roundoff times the low endpoint. -/
theorem normal_half_ulp (m : Nat) (hn : m/8388608 ≠ 0) :
    ulp m/2 ≤ pow2 (-24)*magnitudeRat m := by
  simp only [ulp,magnitudeRat,hn,ite_false]
  have hp : 0 ≤ pow2 (((m/8388608:Nat):Int)-150) := by unfold pow2; positivity
  have hf : (0:Rat) ≤ (m%8388608:Nat) := by positivity
  have hu : pow2 (-24)=(1/16777216:Rat) := by norm_num [pow2]
  rw [hu]
  norm_num at hp ⊢
  nlinarith

/-- A global finite rounding bound includes gradual-underflow error explicitly.
The finite-result hypothesis excludes overflow rather than mapping infinity to zero. -/
theorem nearestMagnitude_global_error (a : Rat) (ha : 0 ≤ a)
    (hfinite : a < magnitudeRat maxFinite+pow2 103) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ pow2 (-24)*a+pow2 (-150) := by
  have he := nearestMagnitude_ulp_error a ha hfinite
  have hlo := (floorMagnitude_spec a ha).2.1
  have hu : 0 ≤ pow2 (-24) := by norm_num [pow2]
  have ht : 0 ≤ pow2 (-150) := by norm_num [pow2]
  by_cases hn : floorMagnitude a/8388608=0
  · have hs : ulp (floorMagnitude a)/2=pow2 (-150) := by simp [ulp,hn,pow2]; norm_num
    rw [hs] at he
    exact he.trans (by nlinarith)
  · have hs := normal_half_ulp (floorMagnitude a) hn
    have hm := mul_le_mul_of_nonneg_left hlo hu
    linarith

/-- Normal exact results admit the usual relative rounding bound, even if their
rounding crosses a binade boundary. -/
theorem nearestMagnitude_relative_error (a : Rat) (ha : 0 ≤ a)
    (hfinite : a < magnitudeRat maxFinite+pow2 103)
    (hn : floorMagnitude a/8388608 ≠ 0) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ pow2 (-24)*a := by
  have he := nearestMagnitude_ulp_error a ha hfinite
  have hs := normal_half_ulp (floorMagnitude a) hn
  have hlo := (floorMagnitude_spec a ha).2.1
  have hm := mul_le_mul_of_nonneg_left hlo (by norm_num [pow2] : 0 ≤ pow2 (-24))
  linarith

/-- Signed finite rounding: relative error plus an absolute subnormal reserve. -/
theorem roundRat_global_error (q : Rat)
    (hfinite : |q| < magnitudeRat maxFinite+pow2 103) (nz : Bool := false) :
    |value (roundRat q nz).bits-q| ≤ pow2 (-24)*|q|+pow2 (-150) := by
  rcases lt_trichotomy q 0 with hneg | heq | hpos
  · rw [abs_of_neg hneg] at hfinite ⊢
    rw [roundRat_value_negative q hneg hfinite nz]
    have he : |-magnitudeRat (nearestMagnitude (-q))-q| =
        |magnitudeRat (nearestMagnitude (-q))-(-q)| := by rw [← abs_neg]; congr 1; ring
    rw [he]
    exact nearestMagnitude_global_error (-q) (by linarith) hfinite
  · subst q
    rw [roundRat_value_zero]
    norm_num [pow2]
  · rw [abs_of_pos hpos] at hfinite ⊢
    rw [roundRat_value_positive q hpos hfinite nz]
    exact nearestMagnitude_global_error q hpos.le hfinite

theorem roundRat_finite_below_overflow (q : Rat)
    (hq : |q| < magnitudeRat maxFinite+pow2 103) (nz : Bool := false) :
    exponent (roundRat q nz).bits < 255 := by
  have ha : (if q<0 then -q else q)=|q| := by
    split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (le_of_not_gt h)).symm
  have ho : ¬magnitudeRat maxFinite+pow2 103 ≤ |q| := by linarith
  simp only [roundRat,ha,if_neg ho]
  exact nearestMagnitude_finite_encoding |q| (abs_nonneg _) _

theorem add_global_error (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hfinite : |value x+value y| < magnitudeRat maxFinite+pow2 103) :
    exponent (add x y).bits < 255 ∧
      |value (add x y).bits-(value x+value y)| ≤ pow2 (-24)*|value x+value y|+pow2 (-150) := by
  rw [add_of_finite x y hx hy]
  exact ⟨roundRat_finite_below_overflow _ hfinite _,roundRat_global_error _ hfinite _⟩

theorem mul_global_error (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hfinite : |value x*value y| < magnitudeRat maxFinite+pow2 103) :
    exponent (mul x y).bits < 255 ∧
      |value (mul x y).bits-value x*value y| ≤ pow2 (-24)*|value x*value y|+pow2 (-150) := by
  rw [mul_of_finite x y hx hy]
  exact ⟨roundRat_finite_below_overflow _ hfinite _,roundRat_global_error _ hfinite _⟩

theorem sub_global_error (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hfinite : |value x-value y| < magnitudeRat maxFinite+pow2 103) :
    exponent (sub x y).bits < 255 ∧
      |value (sub x y).bits-(value x-value y)| ≤ pow2 (-24)*|value x-value y|+pow2 (-150) := by
  have hn : exponent (negate y) < 255 := by simpa only [exponent_negate] using hy
  have hb : |value x+value (negate y)| < magnitudeRat maxFinite+pow2 103 := by
    simpa only [value_negate y hy,sub_eq_add_neg] using hfinite
  simpa only [sub,value_negate y hy,sub_eq_add_neg] using add_global_error x (negate y) hx hn hb

theorem div_of_finite_nonzero (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hnz : isZero y=false) :
    div x y=roundRat (value x/value y) (sign x != sign y) := by
  have hx' : exponent x ≠ 255 := by omega
  have hy' : exponent y ≠ 255 := by omega
  simp [div,isNaN,isInf,hx',hy',hnz,value]

theorem div_global_error (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hnz : isZero y=false)
    (hfinite : |value x/value y| < magnitudeRat maxFinite+pow2 103) :
    exponent (div x y).bits < 255 ∧
      |value (div x y).bits-value x/value y| ≤ pow2 (-24)*|value x/value y|+pow2 (-150) := by
  rw [div_of_finite_nonzero x y hx hy hnz]
  exact ⟨roundRat_finite_below_overflow _ hfinite _,roundRat_global_error _ hfinite _⟩

/-- RNE cannot cross a representable upper bound: that bound would be a
strictly closer candidate. Includes subnormal inputs and tie cases. -/
theorem nearestMagnitude_le_representable (a : Rat) (ha : 0 ≤ a)
    (m : Nat) (hm : m ≤ maxFinite) (hu : a ≤ magnitudeRat m) :
    magnitudeRat (nearestMagnitude a) ≤ magnitudeRat m := by
  have hn := nearestMagnitude_nearest a ha m hm
  by_contra h
  push_neg at h
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hn
  linarith

/-- A single RNE rounding of an exact energy in [0,1] remains in [0,1].
This concerns one aggregate rounding, not independent lobe operations. -/
theorem roundRat_unit_interval (q : Rat) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (nz : Bool := false) :
    0 ≤ value (roundRat q nz).bits ∧ value (roundRat q nz).bits ≤ 1 := by
  by_cases hz : q = 0
  · subst q; rw [roundRat_value_zero]; norm_num
  have hq : 0 < q := lt_of_le_of_ne h0 (Ne.symm hz)
  have hf : q < magnitudeRat maxFinite + pow2 103 := by
    have : (1 : Rat) < magnitudeRat maxFinite + pow2 103 := by
      norm_num [magnitudeRat, maxFinite, pow2]
    linarith
  rw [roundRat_value_positive q hq hf nz]
  have hone : magnitudeRat 1065353216 = 1 := by norm_num [magnitudeRat,pow2]
  refine ⟨magnitudeRat_nonneg _, ?_⟩
  have h := nearestMagnitude_le_representable q h0 1065353216
    (by norm_num [maxFinite]) (by simpa [hone] using h1)
  simpa [hone] using h

end MtlxSpec.Binary32
