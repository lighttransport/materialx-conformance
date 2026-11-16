import MtlxSpec.Binary32Range

/-! Finite nearest/even results stay inside any representable endpoint enclosure.
This upgrades real-operation interval bounds to rounded-operation bounds. -/
namespace MtlxSpec.Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

theorem finite_value_sign (x : Bits) (hf : exponent x<255) :
    value x=if sign x then -magnitudeRat (magnitude x) else magnitudeRat (magnitude x) := by
  simp [value,toRat,show exponent x≠255 by omega]

theorem finite_abs_value (x : Bits) (hf : exponent x<255) :
    |value x|=magnitudeRat (magnitude x) := by
  rw [finite_value_sign x hf]
  cases sign x <;> simp [abs_of_nonneg (magnitudeRat_nonneg _)]

theorem finite_abs_bound (x : Bits) (hf : exponent x<255) :
    |value x|≤magnitudeRat maxFinite := by
  rw [finite_abs_value x hf]
  exact magnitudeRat_strictMono.monotone (finite_magnitude_le x hf)

theorem nearestMagnitude_signed (a : Rat) (ha : 0≤a) (y : Bits) (hy : exponent y<255) :
    |magnitudeRat (nearestMagnitude a)-a|≤|value y-a| := by
  rw [finite_value_sign y hy]
  cases hs : sign y
  · exact nearestMagnitude_nearest a ha _ (finite_magnitude_le y hy)
  · simp only [ite_true]
    have hz := nearestMagnitude_nearest a ha 0 (by norm_num [maxFinite])
    simp only [magnitudeRat_zero,zero_sub,abs_neg,abs_of_nonneg ha] at hz
    apply hz.trans
    have hm := magnitudeRat_nonneg (magnitude y)
    rw [abs_of_nonpos (by linarith : -magnitudeRat (magnitude y)-a≤0)]
    linarith

theorem roundRat_nearest (q : Rat) (nz : Bool)
    (hq : |q|<magnitudeRat maxFinite+pow2 103) (y : Bits) (hy : exponent y<255) :
    |value (roundRat q nz).bits-q|≤|value y-q| := by
  rcases lt_trichotomy q 0 with hn | hz | hp
  · have hfinite : -q<magnitudeRat maxFinite+pow2 103 := by rwa [abs_of_neg hn] at hq
    rw [roundRat_value_negative q hn hfinite nz]
    have h := nearestMagnitude_signed (-q) (by linarith) (negate y) (by simpa [exponent_negate] using hy)
    rw [value_negate y hy] at h
    have hl : |-magnitudeRat (nearestMagnitude (-q))-q|=|magnitudeRat (nearestMagnitude (-q))-(-q)| := by
      rw [← abs_neg];congr 1;ring
    have hr : |-value y-(-q)|=|value y-q| := by rw [← abs_neg];congr 1;ring
    simpa only [hl,hr] using h
  · subst q
    rw [roundRat_value_zero]
    simp
  · have hfinite : q<magnitudeRat maxFinite+pow2 103 := by rwa [abs_of_pos hp] at hq
    rw [roundRat_value_positive q hp hfinite nz]
    exact nearestMagnitude_signed q hp.le y hy

/-- Any nearest representable result lies between representable endpoints that
already enclose the target. This argument does not assume RNE monotonicity. -/
theorem nearest_preserves_interval (r x l u : ℝ) (hl : l≤x) (hu : x≤u)
    (hnl : |r-x|≤|l-x|) (hnu : |r-x|≤|u-x|) : l≤r ∧ r≤u := by
  constructor
  · by_contra h
    have hr : r<x := by linarith
    rw [abs_of_nonpos (by linarith : r-x≤0),abs_of_nonpos (by linarith : l-x≤0)] at hnl
    linarith
  · by_contra h
    have hr : x<r := by linarith
    rw [abs_of_nonneg (by linarith : 0≤r-x),abs_of_nonneg (by linarith : 0≤u-x)] at hnu
    linarith

theorem Enclosure.roundRat_contains (e : Enclosure) (q : Rat) (nz : Bool)
    (h : e.Contains (q:ℝ)) :
    exponent (roundRat q nz).bits<255 ∧ e.Contains (value (roundRat q nz).bits:ℝ) := by
  have hl : value e.lower≤q := by exact_mod_cast h.2.1
  have hu : q≤value e.upper := by exact_mod_cast h.2.2
  have hml := finite_abs_bound e.lower h.1.1
  have hmu := finite_abs_bound e.upper h.1.2
  have hq : |q|≤magnitudeRat maxFinite := by
    rw [abs_le] at hml hmu ⊢
    exact ⟨hml.1.trans hl,hu.trans hmu.2⟩
  have hf : |q|<magnitudeRat maxFinite+pow2 103 := by
    have hp : 0<pow2 103 := by unfold pow2;positivity
    linarith
  have hn1 := roundRat_nearest q nz hf e.lower h.1.1
  have hn2 := roundRat_nearest q nz hf e.upper h.1.2
  have hn1r : |(value (roundRat q nz).bits:ℝ)-(q:ℝ)|≤|(value e.lower:ℝ)-(q:ℝ)| := by exact_mod_cast hn1
  have hn2r : |(value (roundRat q nz).bits:ℝ)-(q:ℝ)|≤|(value e.upper:ℝ)-(q:ℝ)| := by exact_mod_cast hn2
  exact ⟨roundRat_finite_below_overflow q hf nz,h.1,
    nearest_preserves_interval _ _ _ _ h.2.1 h.2.2 hn1r hn2r⟩

theorem Enclosure.sqrt_contains (e : Enclosure) (x : Bits) (hx : exponent x<255)
    (hx0 : 0≤value x) (h : e.Contains (Real.sqrt (value x:ℝ))) :
    exponent (sqrt x).bits<255 ∧ e.Contains (value (sqrt x).bits:ℝ) := by
  have hn : isNaN x=false := by simp [isNaN,show exponent x≠255 by omega]
  by_cases hz : isZero x=true
  · have hm : magnitude x=0 := by simpa [isZero] using hz
    have hv : value x=0 := by rw [finite_value_sign x hx,hm,magnitudeRat_zero];split_ifs <;> rfl
    rw [sqrt_signed_zero x hn hz]
    exact ⟨hx,by simpa [hv] using h⟩
  · have hz0 : isZero x=false := by cases h : isZero x <;> simp_all
    have hs : sign x=false := by
      by_contra hs
      have hs1 : sign x=true := by cases h : sign x <;> simp_all
      have hm0 : 0<magnitude x := Nat.pos_of_ne_zero (by simpa [isZero] using hz)
      have hm := magnitudeRat_strictMono hm0
      rw [magnitudeRat_zero] at hm
      rw [finite_value_sign x hx,hs1] at hx0
      simp only [ite_true] at hx0
      linarith
    have hl := sqrt_positive_nearest x e.lower hx hs hz0 h.1.1
    have hu := sqrt_positive_nearest x e.upper hx hs hz0 h.1.2
    exact ⟨(sqrt_positive_finite_normal x hx hs hz0).2,h.1,
      nearest_preserves_interval _ _ _ _ h.2.1 h.2.2 hl hu⟩

end MtlxSpec.Binary32
