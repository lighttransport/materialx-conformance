import MtlxSpec.Binary32Finite

/-! Exact finite binary64 rounding model for the native albedo lookup.
No host Float operations are used. Arithmetic flags and exceptional propagation
are not yet modeled; overflow is represented by none. -/
namespace MtlxSpec.Binary64

abbrev Bits := UInt64

def fractionSize : Nat := 4503599627370496
def signSize : Nat := 9223372036854775808
def maxFinite : Nat := 9218868437227405311

def magnitude (x : Bits) : Nat := x.toNat % signSize
def exponent (x : Bits) : Nat := magnitude x / fractionSize
def negative (x : Bits) : Bool := x.toNat / signSize != 0

def pow2 (e : Int) : Rat := (2 : Rat)^e

def magnitudeRat (m : Nat) : Rat :=
  let e := m / fractionSize
  let f := m % fractionSize
  if e = 0 then (f : Rat) * pow2 (-1074)
  else ((fractionSize + f : Nat) : Rat) * pow2 ((e : Int)-1075)

/-- Finite decoding rejects infinities and NaNs rather than treating them as zero. -/
def toRat (x : Bits) : Option Rat :=
  if exponent x = 2047 then none
  else some (if negative x then -magnitudeRat (magnitude x) else magnitudeRat (magnitude x))

def floorMagnitude (a : Rat) : Nat :=
  Binary32.floorSearch (fun m => magnitudeRat m ≤ a) 0 maxFinite 64

/-- Exact distance comparison with ties resolved by the significand low bit. -/
def nearestMagnitude (a : Rat) : Nat :=
  let lo := floorMagnitude a
  let l := magnitudeRat lo
  let h := magnitudeRat (lo+1)
  if lo = maxFinite then lo
  else if a-l < h-a then lo
  else if h-a < a-l then lo+1
  else if lo%2 = 0 then lo else lo+1

/-- RNE finite result; none means overflow. The midpoint to virtual 2^1024
is maxFinite + 2^970. An explicit flag preserves exact negative zero. -/
def roundRat (q : Rat) (negativeZero : Bool := false) : Option Bits :=
  let a := |q|
  if magnitudeRat maxFinite + (2 : Rat)^(970 : Int) ≤ a then none
  else
    let s := if q = 0 then negativeZero else q < 0
    some (UInt64.ofNat (nearestMagnitude a + if s then signSize else 0))

/-- The binary search always stays inside the finite magnitude bracket. -/
theorem floorMagnitude_bounds (a : Rat) : floorMagnitude a ≤ maxFinite := by
  exact (Binary32.floorSearch_bounds (fun m => magnitudeRat m ≤ a) 64 0 maxFinite
    (Nat.zero_le _)).2

theorem magnitudeRat_zero : magnitudeRat 0 = 0 := by
  norm_num [magnitudeRat, fractionSize, pow2]

theorem magnitudeRat_one : magnitudeRat 4607182418800017408 = 1 := by
  norm_num [magnitudeRat, fractionSize, pow2]

theorem magnitudeRat_smallest : magnitudeRat 1 = pow2 (-1074) := by
  norm_num [magnitudeRat, fractionSize, pow2]

example : toRat (UInt64.ofNat 4607182418800017408) = some 1 := by
  norm_num [toRat, exponent, magnitude, negative, signSize, fractionSize, magnitudeRat, pow2]

example : toRat (UInt64.ofNat 9218868437227405312) = none := by
  norm_num [toRat, exponent, magnitude, signSize, fractionSize]

theorem magnitudeRat_succ (m : Nat) :
    magnitudeRat (m+1) = magnitudeRat m+
      (if m/4503599627370496 = 0 then pow2 (-1074) else pow2 (((m/4503599627370496 : Nat) : Int)-1075)) := by
  set e := m/4503599627370496 with he
  set f := m%4503599627370496 with hf
  have hmod : f < 4503599627370496 := Nat.mod_lt _ (by norm_num)
  by_cases hcarry : f+1=4503599627370496
  · have hnext : (m+1)/4503599627370496=e+1 := by omega
    have hfrac : (m+1)%4503599627370496=0 := by omega
    simp only [magnitudeRat, fractionSize, ← he, ← hf, hnext, hfrac]
    by_cases hz : e=0
    · norm_num [hz, show f=4503599627370495 by omega, pow2] <;> ring
    · have he1 : e+1 ≠ 0 := by omega
      simp only [if_neg hz, if_neg he1, add_zero]
      have hf1 : f=4503599627370495 := by omega
      rw [hf1]
      unfold pow2
      push_cast
      rw [show (e : Int)+1-1075 = ((e : Int)-1075)+1 by omega,
        zpow_add₀ (by norm_num : (2:Rat) ≠ 0)]
      norm_num
      ring
  · have hnext : (m+1)/4503599627370496=e := by omega
    have hfrac : (m+1)%4503599627370496=f+1 := by omega
    simp only [magnitudeRat, fractionSize, ← he, ← hf, hnext, hfrac]
    by_cases hz : e=0
    · simp [hz]; ring
    · simp only [if_neg hz]
      push_cast
      ring

theorem magnitudeRat_strictMono : StrictMono magnitudeRat := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [magnitudeRat_succ]
  have hp : 0 < (if n/4503599627370496=0 then pow2 (-1074) else pow2 (((n/4503599627370496 : Nat) : Int)-1075)) := by
    split_ifs <;> unfold pow2 <;> positivity
  linarith


theorem floorMagnitude_spec (a : Rat) (ha : 0 ≤ a) :
    floorMagnitude a ≤ maxFinite ∧ magnitudeRat (floorMagnitude a) ≤ a ∧
      (floorMagnitude a=maxFinite ∨ a < magnitudeRat (floorMagnitude a+1)) := by
  have hb := Binary32.floorSearch_bounds (fun m => magnitudeRat m ≤ a) 64 0 maxFinite (by norm_num [maxFinite])
  have hs := Binary32.floorSearch_boundary (fun m => magnitudeRat m ≤ a) 64 0 maxFinite
    (by norm_num [maxFinite]) (by simpa [magnitudeRat, fractionSize] using ha) (by norm_num [maxFinite])
  refine ⟨hb.2, ?_, ?_⟩
  · simpa [floorMagnitude] using hs.1
  · rcases hs.2 with he | he
    · exact Or.inl he
    · exact Or.inr (by simpa [floorMagnitude] using he)

theorem nearestMagnitude_adjacent (a : Rat) :
    nearestMagnitude a=floorMagnitude a ∨ nearestMagnitude a=floorMagnitude a+1 := by
  simp only [nearestMagnitude]
  split_ifs <;> simp

theorem nearestMagnitude_le_max (a : Rat) (ha : 0 ≤ a) : nearestMagnitude a ≤ maxFinite := by
  have hs := (floorMagnitude_spec a ha).1
  simp only [nearestMagnitude]
  split_ifs <;> omega

/-- Nearest-even selection is genuinely nearest among all positive finite encodings. -/
theorem nearestMagnitude_nearest (a : Rat) (ha : 0 ≤ a) (m : Nat) (hm : m ≤ maxFinite) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ |magnitudeRat m-a| := by
  obtain ⟨hbound,hlo,hhi⟩ := floorMagnitude_spec a ha
  have hmono := magnitudeRat_strictMono.monotone
  simp only [nearestMagnitude]
  split_ifs with he hleft hright heven
  · have hmv : magnitudeRat m ≤ magnitudeRat (floorMagnitude a) := hmono (by omega)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  all_goals
    have hupper : a < magnitudeRat (floorMagnitude a+1) := hhi.resolve_left he
    have hstep : magnitudeRat (floorMagnitude a) < magnitudeRat (floorMagnitude a+1) :=
      magnitudeRat_strictMono (by omega)
    by_cases hml : m ≤ floorMagnitude a
    · have hmv := hmono hml
      rw [abs_of_nonpos (by linarith : magnitudeRat m-a ≤ 0)]
      rw [abs_le]
      constructor <;> linarith
    · have hmv := hmono (show floorMagnitude a+1 ≤ m by omega)
      rw [abs_of_nonneg (by linarith : 0 ≤ magnitudeRat m-a)]
      rw [abs_le]
      constructor <;> linarith

def ulp (m : Nat) : Rat :=
  if m/4503599627370496=0 then pow2 (-1074) else pow2 (((m/4503599627370496 : Nat) : Int)-1075)

theorem maxFinite_value : magnitudeRat maxFinite=pow2 1024-pow2 971 := by
  norm_num [magnitudeRat,maxFinite,pow2,fractionSize]
  rw [show (1024 : Nat) = 970 + 54 by decide, show (971 : Nat) = 970 + 1 by decide, pow_add, pow_add]
  norm_num <;> ring

theorem overflow_midpoint : magnitudeRat maxFinite+pow2 970 =
    (magnitudeRat maxFinite+pow2 1024)/2 := by
  norm_num [magnitudeRat,maxFinite,pow2,fractionSize]
  rw [show (1024 : Nat) = 970 + 54 by decide, show (971 : Nat) = 970 + 1 by decide, pow_add, pow_add]
  norm_num <;> ring

/-- Half-ULP absolute rounding error, including gradual underflow. -/
theorem nearestMagnitude_ulp_error (a : Rat) (ha : 0 ≤ a)
    (hfinite : a < magnitudeRat maxFinite+pow2 970) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ ulp (floorMagnitude a)/2 := by
  obtain ⟨hbound,hlo,hhi⟩ := floorMagnitude_spec a ha
  by_cases he : floorMagnitude a=maxFinite
  · have hr : nearestMagnitude a=maxFinite := by simp [nearestMagnitude,he]
    rw [hr,he,abs_of_nonpos (by simpa [he] using hlo)]
    have hu : ulp maxFinite/2=pow2 970 := by
      norm_num [ulp,maxFinite,pow2]
      rw [show (971 : Nat) = 970 + 1 by decide, pow_add]
      norm_num
    rw [hu]
    linarith
  · have hb : floorMagnitude a+1 ≤ maxFinite := by omega
    have h1 := nearestMagnitude_nearest a ha (floorMagnitude a) hbound
    have h2 := nearestMagnitude_nearest a ha (floorMagnitude a+1) hb
    have hupper := hhi.resolve_left he
    rw [abs_of_nonpos (by linarith : magnitudeRat (floorMagnitude a)-a ≤ 0)] at h1
    rw [abs_of_nonneg (by linarith : 0 ≤ magnitudeRat (floorMagnitude a+1)-a)] at h2
    have hs := magnitudeRat_succ (floorMagnitude a)
    change magnitudeRat (floorMagnitude a+1)=magnitudeRat (floorMagnitude a)+ulp (floorMagnitude a) at hs
    linarith

/-- Absolute binary64 magnitude-rounding error below 2. -/
theorem nearestMagnitude_small_error (a : Rat) (ha : 0 ≤ a) (haB : a < 2) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ pow2 (-53) := by
  have hB : magnitudeRat 4611686018427387904 = 2 := by
    norm_num [magnitudeRat, fractionSize, pow2]
  have hmax := magnitudeRat_strictMono.monotone
    (show 4611686018427387904 ≤ maxFinite by norm_num [maxFinite])
  rw [hB] at hmax
  have hp : (0 : Rat) < pow2 970 := by unfold pow2; positivity
  have herr := nearestMagnitude_ulp_error a ha (by linarith)
  have hlo := (floorMagnitude_spec a ha).2.1
  have hn : floorMagnitude a < 4611686018427387904 := by
    by_contra h
    have hm := magnitudeRat_strictMono.monotone
      (show 4611686018427387904 ≤ floorMagnitude a by omega)
    rw [hB] at hm
    linarith
  have he : floorMagnitude a / 4503599627370496 ≤ 1023 := by omega
  have hu : ulp (floorMagnitude a)/2 ≤ pow2 (-53) := by
    unfold ulp
    split_ifs with hz
    · have hpow : pow2 (-1074) ≤ pow2 (-52) := by
        unfold pow2
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hid : pow2 (-52)/2 = pow2 (-53) := by norm_num [pow2]
      linarith
    · have hx : ((floorMagnitude a / 4503599627370496 : Nat) : Int)-1075 ≤ -52 := by omega
      have hpow : pow2 (((floorMagnitude a / 4503599627370496 : Nat) : Int)-1075) ≤ pow2 (-52) := by
        unfold pow2
        exact zpow_le_zpow_right₀ (by norm_num) hx
      have hid : pow2 (-52)/2 = pow2 (-53) := by norm_num [pow2]
      linarith
  exact herr.trans hu

/-- Absolute binary64 magnitude-rounding error below 128. -/
theorem nearestMagnitude_lookup_error (a : Rat) (ha : 0 ≤ a) (haB : a < 128) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ pow2 (-47) := by
  have hB : magnitudeRat 4638707616191610880 = 128 := by
    norm_num [magnitudeRat, fractionSize, pow2]
  have hmax := magnitudeRat_strictMono.monotone
    (show 4638707616191610880 ≤ maxFinite by norm_num [maxFinite])
  rw [hB] at hmax
  have hp : (0 : Rat) < pow2 970 := by unfold pow2; positivity
  have herr := nearestMagnitude_ulp_error a ha (by linarith)
  have hlo := (floorMagnitude_spec a ha).2.1
  have hn : floorMagnitude a < 4638707616191610880 := by
    by_contra h
    have hm := magnitudeRat_strictMono.monotone
      (show 4638707616191610880 ≤ floorMagnitude a by omega)
    rw [hB] at hm
    linarith
  have he : floorMagnitude a / 4503599627370496 ≤ 1029 := by omega
  have hu : ulp (floorMagnitude a)/2 ≤ pow2 (-47) := by
    unfold ulp
    split_ifs with hz
    · have hpow : pow2 (-1074) ≤ pow2 (-46) := by
        unfold pow2
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hid : pow2 (-46)/2 = pow2 (-47) := by norm_num [pow2]
      linarith
    · have hx : ((floorMagnitude a / 4503599627370496 : Nat) : Int)-1075 ≤ -46 := by omega
      have hpow : pow2 (((floorMagnitude a / 4503599627370496 : Nat) : Int)-1075) ≤ pow2 (-46) := by
        unfold pow2
        exact zpow_le_zpow_right₀ (by norm_num) hx
      have hid : pow2 (-46)/2 = pow2 (-47) := by norm_num [pow2]
      linarith
  exact herr.trans hu

/-- Pack finite magnitude and sign; the range lemma below excludes wraparound. -/
def pack (s : Bool) (m : Nat) : Bits := UInt64.ofNat (m + if s then signSize else 0)

theorem magnitude_pack (s : Bool) (m : Nat) (hm : m < signSize) :
    magnitude (pack s m) = m := by
  cases s <;> simp [pack, magnitude, signSize] <;> norm_num [signSize] at hm <;> omega

theorem negative_pack (s : Bool) (m : Nat) (hm : m < signSize) :
    negative (pack s m) = s := by
  cases s <;> simp [pack, negative, signSize] <;> norm_num [signSize] at hm <;> omega

theorem toRat_pack (s : Bool) (m : Nat) (hm : m ≤ maxFinite) :
    toRat (pack s m) = some (if s then -magnitudeRat m else magnitudeRat m) := by
  have hr : m < signSize := by norm_num [maxFinite,signSize] at hm ⊢; omega
  have he : exponent (pack s m) ≠ 2047 := by
    unfold exponent
    rw [magnitude_pack s m hr]
    norm_num [maxFinite,fractionSize] at hm ⊢
    omega
  simp [toRat,he,magnitude_pack s m hr,negative_pack s m hr]

/-- The finite result returned by roundRat decodes to its signed rounded
magnitude. This ties the rational rounding proofs to the actual UInt64 result. -/
theorem roundRat_decode (q : Rat) (nz : Bool)
    (hf : |q| < magnitudeRat maxFinite + (2 : Rat)^(970 : Int)) :
    (roundRat q nz).bind toRat =
      some (if (if q = 0 then nz else q < 0) then
        -magnitudeRat (nearestMagnitude |q|) else magnitudeRat (nearestMagnitude |q|)) := by
  have ho : ¬magnitudeRat maxFinite + (2 : Rat)^(970 : Int) ≤ |q| := not_le.mpr hf
  simp only [roundRat,ho,ite_false]
  exact toRat_pack _ _ (nearestMagnitude_le_max |q| (abs_nonneg q))

theorem nearestMagnitude_zero : nearestMagnitude 0 = 0 := by
  have hn := nearestMagnitude_nearest 0 (by norm_num) 0 (by norm_num [maxFinite])
  rw [magnitudeRat_zero,sub_zero,sub_zero,abs_zero] at hn
  have hv : magnitudeRat (nearestMagnitude 0) = 0 := abs_nonpos_iff.mp hn
  exact magnitudeRat_strictMono.injective (hv.trans magnitudeRat_zero.symm)

/-- Rational value selected by finite nearest rounding. Signed zero remains
available in the bit result; this value intentionally forgets its sign. -/
def roundedValue (q : Rat) : Rat :=
  if q < 0 then -magnitudeRat (nearestMagnitude |q|)
  else magnitudeRat (nearestMagnitude |q|)

theorem roundRat_decode_value (q : Rat) (nz : Bool)
    (hf : |q| < magnitudeRat maxFinite + (2 : Rat)^(970 : Int)) :
    (roundRat q nz).bind toRat = some (roundedValue q) := by
  rw [roundRat_decode q nz hf]
  by_cases hz : q = 0
  · subst q
    simp [roundedValue,nearestMagnitude_zero,magnitudeRat_zero]
  · simp [roundedValue,hz]

/-- Signed value error is exactly the unsigned magnitude error. -/
theorem roundedValue_error_eq (q : Rat) :
    |roundedValue q - q| = |magnitudeRat (nearestMagnitude |q|) - (|q|)| := by
  unfold roundedValue
  split_ifs with h
  · rw [abs_of_neg h]
    rw [← abs_neg]
    congr 1
    ring
  · rw [abs_of_nonneg (le_of_not_gt h)]

theorem roundedValue_small_error (q : Rat) (hq : |q| < 2) :
    |roundedValue q - q| ≤ pow2 (-53) := by
  rw [roundedValue_error_eq]
  exact nearestMagnitude_small_error |q| (abs_nonneg q) hq

theorem roundedValue_lookup_error (q : Rat) (hq : |q| < 128) :
    |roundedValue q - q| ≤ pow2 (-47) := by
  rw [roundedValue_error_eq]
  exact nearestMagnitude_lookup_error |q| (abs_nonneg q) hq

/-- Exactly representable nonnegative values are fixed by nearest rounding. -/
theorem nearestMagnitude_exact (m : Nat) (hm : m ≤ maxFinite) :
    magnitudeRat (nearestMagnitude (magnitudeRat m)) = magnitudeRat m := by
  have hn : 0 ≤ magnitudeRat m := by
    dsimp only [magnitudeRat]
    split_ifs <;> unfold pow2 <;> positivity
  have h := nearestMagnitude_nearest (magnitudeRat m) hn m hm
  rw [sub_self,abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem roundedValue_one : roundedValue 1 = 1 := by
  have h := nearestMagnitude_exact 4607182418800017408 (by norm_num [maxFinite])
  rw [magnitudeRat_one] at h
  norm_num [roundedValue]
  exact h

/-- Exact midpoint selection chooses the even low significand, including
subnormal/normal and binade transitions. -/
theorem nearestMagnitude_tie_even (a : Rat)
    (hne : floorMagnitude a ≠ maxFinite)
    (htie : a-magnitudeRat (floorMagnitude a)=magnitudeRat (floorMagnitude a+1)-a) :
    nearestMagnitude a = if floorMagnitude a%2=0 then floorMagnitude a else floorMagnitude a+1 := by
  simp [nearestMagnitude,hne,htie]

theorem magnitudeRat_nonneg (m : Nat) : 0 ≤ magnitudeRat m := by
  dsimp only [magnitudeRat]
  split_ifs <;> unfold pow2 <;> positivity

/-- Nearest rounding cannot cross a representable lower bound. -/
theorem nearestMagnitude_ge_representable (a : Rat) (ha : 0 ≤ a)
    (m : Nat) (hm : m ≤ maxFinite) (hl : magnitudeRat m ≤ a) :
    magnitudeRat m ≤ magnitudeRat (nearestMagnitude a) := by
  have hn := nearestMagnitude_nearest a ha m hm
  by_contra h
  have hr : magnitudeRat (nearestMagnitude a) < magnitudeRat m := lt_of_not_ge h
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)] at hn
  linarith

theorem abs_roundedValue (q : Rat) :
    |roundedValue q| = magnitudeRat (nearestMagnitude |q|) := by
  unfold roundedValue
  split_ifs <;> simp [abs_of_nonneg (magnitudeRat_nonneg _)]

theorem roundedValue_nonneg (q : Rat) (hq : 0 ≤ q) : 0 ≤ roundedValue q := by
  simp only [roundedValue,not_lt.mpr hq,ite_false]
  exact magnitudeRat_nonneg _

end MtlxSpec.Binary64
