import MtlxSpec.Binary32Sqrt

/-!
# Outward finite binary32 enclosures
Adjacent encodings around a correctly rounded result enclose the exact real
operation, including cancellation and gradual underflow. Enclosures touching
infinity are rejected explicitly; the convenience `value` accessor is never
used to interpret an exceptional endpoint.
-/
namespace MtlxSpec.Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

structure Enclosure where
  lower : Bits
  upper : Bits
  deriving Repr, DecidableEq

def nextUp (x : Bits) : Bits :=
  if sign x then
    if magnitude x=0 then pack false 1 else pack true (magnitude x-1)
  else pack false (magnitude x+1)

def nextDown (x : Bits) : Bits := negate (nextUp (negate x))

def around (x : Bits) : Option Enclosure :=
  if magnitude x < maxFinite then some ⟨nextDown x,nextUp x⟩ else none

theorem negate_pack (s : Bool) (m : Nat) (hm : m < 2147483648) :
    negate (pack s m)=pack (!s) m := by
  simp only [negate,magnitude_pack s m hm,sign_pack s m hm]

theorem nextUp_pack (s : Bool) (m : Nat) (hm : m < 2147483648) :
    nextUp (pack s m)=if s then (if m=0 then pack false 1 else pack true (m-1))
      else pack false (m+1) := by
  simp only [nextUp,magnitude_pack s m hm,sign_pack s m hm]

theorem nextDown_pack (s : Bool) (m : Nat) (hm : m ≤ maxFinite) :
    nextDown (pack s m)=if s then pack true (m+1) else
      (if m=0 then pack true 1 else pack false (m-1)) := by
  have hm0 : m < 2147483648 := by norm_num [maxFinite] at hm; omega
  have hm1 : m+1 < 2147483648 := by norm_num [maxFinite] at hm; omega
  have hmp : m-1 < 2147483648 := by omega
  rw [nextDown,negate_pack s m hm0,nextUp_pack (!s) m hm0]
  cases s
  · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    split_ifs with hz
    · rw [negate_pack false 1 (by norm_num)]; rfl
    · rw [negate_pack true (m-1) hmp]; rfl
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    rw [negate_pack false (m+1) hm1]
    rfl

theorem magnitude_neighbors (a : Rat) (ha : 0 ≤ a)
    (hm : nearestMagnitude a < maxFinite) :
    magnitudeRat (nearestMagnitude a-1) ≤ a ∧ a ≤ magnitudeRat (nearestMagnitude a+1) := by
  obtain ⟨hf,hlo,hhi⟩ := floorMagnitude_spec a ha
  have hadj := nearestMagnitude_adjacent a
  have hfloor : floorMagnitude a < maxFinite := by omega
  have hupper := (hhi.resolve_left (by omega : floorMagnitude a ≠ maxFinite)).le
  have hp : nearestMagnitude a-1 ≤ floorMagnitude a := by omega
  have hn : floorMagnitude a+1 ≤ nearestMagnitude a+1 := by omega
  exact ⟨(magnitudeRat_strictMono.monotone hp).trans hlo,hupper.trans (magnitudeRat_strictMono.monotone hn)⟩

/-- Adjacent float endpoints enclose an exact nonnegative rational rounded by
nearest/even. The zero result uses a negative lower endpoint. -/
theorem neighbors_nonnegative (a : Rat) (ha : 0 ≤ a)
    (hm : nearestMagnitude a < maxFinite) :
    value (nextDown (pack false (nearestMagnitude a))) ≤ a ∧
      a ≤ value (nextUp (pack false (nearestMagnitude a))) := by
  let m := nearestMagnitude a
  have hb : m ≤ maxFinite := hm.le
  have hnext : m+1 ≤ maxFinite := by omega
  have hprev : m-1 ≤ maxFinite := by omega
  have hm31 : m < 2147483648 := by norm_num [maxFinite] at hm; omega
  rw [nextDown_pack false m hb,nextUp_pack false m hm31]
  simp only [Bool.false_eq_true,ite_false]
  rw [value_pack false (m+1) hnext]
  simp only [Bool.false_eq_true,ite_false]
  obtain ⟨hl,hu⟩ := magnitude_neighbors a ha hm
  refine ⟨?_,hu⟩
  split_ifs with hz
  · rw [value_pack true 1 (by norm_num [maxFinite])]
    simp only [ite_true]
    have hn := magnitudeRat_nonneg 1
    linarith
  · rw [value_pack false (m-1) hprev]
    simpa using hl

theorem neighbors_negative (a : Rat) (ha : 0 ≤ a)
    (hm : nearestMagnitude a < maxFinite) :
    value (nextDown (pack true (nearestMagnitude a))) ≤ -a ∧
      -a ≤ value (nextUp (pack true (nearestMagnitude a))) := by
  let m := nearestMagnitude a
  have hb : m ≤ maxFinite := hm.le
  have hnext : m+1 ≤ maxFinite := by omega
  have hprev : m-1 ≤ maxFinite := by omega
  have hm31 : m < 2147483648 := by norm_num [maxFinite] at hm; omega
  rw [nextDown_pack true m hb,nextUp_pack true m hm31]
  simp only [ite_true]
  rw [value_pack true (m+1) hnext]
  simp only [ite_true]
  obtain ⟨hl,hu⟩ := magnitude_neighbors a ha hm
  refine ⟨by linarith,?_⟩
  split_ifs with hz
  · rw [value_pack false 1 (by norm_num [maxFinite])]
    simp only [Bool.false_eq_true,ite_false]
    have hn := magnitudeRat_nonneg 1
    linarith
  · rw [value_pack true (m-1) hprev]
    simp only [ite_true]
    linarith

theorem neighbors_finite (s : Bool) (m : Nat) (hm : m < maxFinite) :
    exponent (nextDown (pack s m)) < 255 ∧ exponent (nextUp (pack s m)) < 255 := by
  have hm31 : m < 2147483648 := by norm_num [maxFinite] at hm; omega
  have hmax : 1 ≤ maxFinite := by norm_num [maxFinite]
  rw [nextDown_pack s m hm.le,nextUp_pack s m hm31]
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals split_ifs <;> constructor <;> apply pack_finite <;> omega

theorem roundRat_bits_of_abs (q : Rat) (nz : Bool)
    (hf : |q| < magnitudeRat maxFinite+pow2 103) :
    (roundRat q nz).bits=pack (if q=0 then nz else decide (q<0)) (nearestMagnitude |q|) := by
  have ha : (if q<0 then -q else q)=|q| := by
    split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (le_of_not_gt h)).symm
  have ho : ¬magnitudeRat maxFinite+pow2 103 ≤ |q| := by linarith
  simp only [roundRat,ha,if_neg ho]
  rfl

theorem roundRat_neighbors (q : Rat) (nz : Bool)
    (hf : |q| < magnitudeRat maxFinite+pow2 103) (hm : nearestMagnitude |q| < maxFinite) :
    value (nextDown (roundRat q nz).bits) ≤ q ∧ q ≤ value (nextUp (roundRat q nz).bits) := by
  rw [roundRat_bits_of_abs q nz hf]
  rcases lt_trichotomy q 0 with hneg | heq | hpos
  · simp only [ne_of_lt hneg,ite_false,hneg,decide_true,abs_of_neg hneg]
    simpa only [neg_neg] using neighbors_negative (-q) (by linarith) (by simpa only [abs_of_neg hneg] using hm)
  · subst q
    simp only [ite_true,abs_zero,nearestMagnitude_zero]
    cases nz
    · simpa only [nearestMagnitude_zero,neg_zero] using neighbors_nonnegative 0 (by norm_num) (by norm_num [nearestMagnitude_zero,maxFinite])
    · simpa only [nearestMagnitude_zero,neg_zero] using neighbors_negative 0 (by norm_num) (by norm_num [nearestMagnitude_zero,maxFinite])
  · simp only [ne_of_gt hpos,ite_false,show ¬q<0 by linarith,decide_false,abs_of_pos hpos]
    exact neighbors_nonnegative q hpos.le (by simpa only [abs_of_pos hpos] using hm)

theorem sqrtNearest_lt_max (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    sqrtNearest a < maxFinite := by
  have hlo := (sqrtFloor_spec a ha hmax).2.1
  have hfloor : sqrtFloor a < 1602224128 := by
    by_contra h
    have hv := magnitudeRat_strictMono.monotone (show 1602224128 ≤ sqrtFloor a by omega)
    have hp : 0 < magnitudeRat 1602224128 := by norm_num [magnitudeRat,pow2]
    have hc : magnitudeRat maxFinite < magnitudeRat 1602224128*magnitudeRat 1602224128 := by
      norm_num [maxFinite,maxFinite_value,magnitudeRat,pow2]
    nlinarith
  have hi : 1602224128+1 < maxFinite := by norm_num [maxFinite]
  rcases sqrtNearest_adjacent a with h | h <;> omega

theorem sqrt_neighbors_nonnegative (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    (value (nextDown (pack false (sqrtNearest a))):ℝ) ≤ Real.sqrt (a:ℝ) ∧
      Real.sqrt (a:ℝ) ≤ (value (nextUp (pack false (sqrtNearest a))):ℝ) := by
  let m := sqrtNearest a
  have hm := sqrtNearest_lt_max a ha hmax
  have hnext : m+1 ≤ maxFinite := by omega
  have hprev : m-1 ≤ maxFinite := by omega
  have hm31 : m < 2147483648 := by norm_num [maxFinite] at hm; omega
  obtain ⟨hl,hu⟩ := sqrtFloor_real_bracket a ha hmax
  have hadj := sqrtNearest_adjacent a
  have hp : m-1 ≤ sqrtFloor a := by omega
  have hn : sqrtFloor a+1 ≤ m+1 := by omega
  have hlb := (Rat.cast_le (K := ℝ)).2 (magnitudeRat_strictMono.monotone hp)
  have hub := (Rat.cast_le (K := ℝ)).2 (magnitudeRat_strictMono.monotone hn)
  rw [nextDown_pack false m hm.le,nextUp_pack false m hm31]
  simp only [Bool.false_eq_true,ite_false]
  rw [value_pack false (m+1) hnext]
  simp only [Bool.false_eq_true,ite_false]
  refine ⟨?_,hu.le.trans hub⟩
  split_ifs with hz
  · rw [value_pack true 1 (by norm_num [maxFinite])]
    simp only [ite_true,Rat.cast_neg]
    have h0 := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg 1)
    have hr := Real.sqrt_nonneg (a:ℝ)
    linarith
  · rw [value_pack false (m-1) hprev]
    simpa using hlb.trans hl

def Enclosure.Finite (e : Enclosure) : Prop := exponent e.lower < 255 ∧ exponent e.upper < 255

def Enclosure.Contains (e : Enclosure) (r : ℝ) : Prop :=
  e.Finite ∧ (value e.lower:ℝ) ≤ r ∧ r ≤ (value e.upper:ℝ)

theorem around_infinity (s : Bool) : around (infinity s)=none := by
  simp only [around,infinity,magnitude_pack s 2139095040 (by norm_num)]
  norm_num [maxFinite]

theorem around_quietNaN : around quietNaN=none := by norm_num [around,quietNaN,magnitude,maxFinite]

/-- Acceptance itself excludes overflow and nonfinite endpoint interpretations. -/
theorem around_roundRat_sound (q : Rat) (nz : Bool) (e : Enclosure)
    (he : around (roundRat q nz).bits=some e) : e.Contains (q:ℝ) := by
  have ha : (if q<0 then -q else q)=|q| := by
    split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (le_of_not_gt h)).symm
  by_cases ho : magnitudeRat maxFinite+pow2 103 ≤ |q|
  · have hb : (roundRat q nz).bits=infinity (if q=0 then nz else decide (q<0)) := by
      simp only [roundRat,ha,if_pos ho]
      rfl
    rw [hb,around_infinity] at he
    cases he
  · have hf : |q| < magnitudeRat maxFinite+pow2 103 := lt_of_not_ge ho
    have hb := roundRat_bits_of_abs q nz hf
    rw [hb] at he
    let s := if q=0 then nz else decide (q<0)
    let m := nearestMagnitude |q|
    have hm31 : m < 2147483648 := by
      have h := nearestMagnitude_le_max |q| (abs_nonneg q)
      norm_num [maxFinite] at h
      omega
    change around (pack s m)=some e at he
    simp only [around,magnitude_pack s m hm31] at he
    split_ifs at he with hm
    · cases (Option.some.inj he)
      have hfend := neighbors_finite s m hm
      have hbounds := roundRat_neighbors q nz hf hm
      rw [hb] at hbounds
      exact ⟨hfend,(Rat.cast_le (K := ℝ)).2 hbounds.1,(Rat.cast_le (K := ℝ)).2 hbounds.2⟩

/-- The exact-operation definitions reject nonfinite operands before enclosure. -/
def boundAdd (x y : Bits) : Option Enclosure :=
  if exponent x < 255 ∧ exponent y < 255 then around (add x y).bits else none

def boundSub (x y : Bits) : Option Enclosure :=
  if exponent x < 255 ∧ exponent y < 255 then around (sub x y).bits else none

def boundMul (x y : Bits) : Option Enclosure :=
  if exponent x < 255 ∧ exponent y < 255 then around (mul x y).bits else none

def boundDiv (x y : Bits) : Option Enclosure :=
  if exponent x < 255 ∧ exponent y < 255 ∧ isZero y=false then around (div x y).bits else none

def boundSqrt (x : Bits) : Option Enclosure :=
  if exponent x < 255 then around (sqrt x).bits else none

theorem boundAdd_sound (x y : Bits) (e : Enclosure) (he : boundAdd x y=some e) :
    exponent x < 255 ∧ exponent y < 255 ∧ e.Contains ((value x:ℝ)+(value y:ℝ)) := by
  unfold boundAdd at he
  split_ifs at he with h
  · rw [add_of_finite x y h.1 h.2] at he
    have hs := around_roundRat_sound _ _ _ he
    push_cast at hs
    exact ⟨h.1,h.2,hs⟩

theorem boundSub_sound (x y : Bits) (e : Enclosure) (he : boundSub x y=some e) :
    exponent x < 255 ∧ exponent y < 255 ∧ e.Contains ((value x:ℝ)-(value y:ℝ)) := by
  unfold boundSub at he
  split_ifs at he with h
  · have hy : exponent (negate y) < 255 := by simpa only [exponent_negate] using h.2
    rw [sub,add_of_finite x (negate y) h.1 hy,value_negate y h.2] at he
    have hs := around_roundRat_sound _ _ _ he
    push_cast at hs
    exact ⟨h.1,h.2,hs⟩

theorem boundMul_sound (x y : Bits) (e : Enclosure) (he : boundMul x y=some e) :
    exponent x < 255 ∧ exponent y < 255 ∧ e.Contains ((value x:ℝ)*(value y:ℝ)) := by
  unfold boundMul at he
  split_ifs at he with h
  · rw [mul_of_finite x y h.1 h.2] at he
    have hs := around_roundRat_sound _ _ _ he
    push_cast at hs
    exact ⟨h.1,h.2,hs⟩

theorem boundDiv_sound (x y : Bits) (e : Enclosure) (he : boundDiv x y=some e) :
    exponent x < 255 ∧ exponent y < 255 ∧ isZero y=false ∧
      e.Contains ((value x:ℝ)/(value y:ℝ)) := by
  unfold boundDiv at he
  split_ifs at he with h
  · rw [div_of_finite_nonzero x y h.1 h.2.1 h.2.2] at he
    have hs := around_roundRat_sound _ _ _ he
    push_cast at hs
    exact ⟨h.1,h.2.1,h.2.2,hs⟩

theorem magnitude_negate (x : Bits) : magnitude (negate x)=magnitude x := by
  exact magnitude_pack _ _ (magnitude_lt x)

theorem nextUp_zero (x : Bits) (hz : magnitude x=0) : nextUp x=pack false 1 := by
  simp [nextUp,hz]

theorem around_zero (x : Bits) (hz : magnitude x=0) :
    around x=some ⟨pack true 1,pack false 1⟩ := by
  have hu := nextUp_zero x hz
  have hd : nextDown x=pack true 1 := by
    rw [nextDown,nextUp_zero (negate x) (by rw [magnitude_negate,hz]),negate_pack false 1 (by norm_num)]
    rfl
  simp [around,hz,maxFinite,hu,hd]

theorem around_zero_sound (x : Bits) (e : Enclosure) (hz : magnitude x=0)
    (he : around x=some e) : e.Contains 0 := by
  rw [around_zero x hz] at he
  cases (Option.some.inj he)
  have hb : 1 ≤ maxFinite := by norm_num [maxFinite]
  have hl : value (pack true 1)= -magnitudeRat 1 := by simpa using value_pack true 1 hb
  have hu : value (pack false 1)=magnitudeRat 1 := by simpa using value_pack false 1 hb
  have hn := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg 1)
  exact ⟨⟨pack_finite true 1 hb,pack_finite false 1 hb⟩,
    by simpa only [hl,Rat.cast_neg] using neg_nonpos.mpr hn,
    by simpa only [hu] using hn⟩

/-- Square-root intervals include signed zero, subnormal inputs and the exact
real root; accepted intervals cannot come from negative or exceptional inputs. -/
theorem boundSqrt_sound (x : Bits) (e : Enclosure) (he : boundSqrt x=some e) :
    exponent x < 255 ∧ 0 ≤ value x ∧ e.Contains (Real.sqrt (value x:ℝ)) := by
  unfold boundSqrt at he
  split_ifs at he with hf
  have hn : isNaN x=false := by simp [isNaN,show exponent x ≠ 255 by omega]
  by_cases hz : isZero x=true
  · have hm : magnitude x=0 := by simpa [isZero] using hz
    have hv : value x=0 := by simp [value,toRat,show exponent x ≠ 255 by omega,hm,magnitudeRat_zero]
    rw [sqrt_signed_zero x hn hz] at he
    refine ⟨hf,by rw [hv],?_⟩
    simpa only [hv,Rat.cast_zero,Real.sqrt_zero] using around_zero_sound x e hm he
  · have hz0 : isZero x=false := by cases h : isZero x <;> simp_all
    by_cases hs : sign x=false
    · obtain ⟨ha,hmax⟩ := finite_nonnegative_bounds x hf hs
      rw [sqrt_of_finite_positive x hf hs hz0] at he
      have hm := sqrtNearest_lt_max (value x) ha hmax
      have hm31 : sqrtNearest (value x) < 2147483648 := by norm_num [maxFinite] at hm; omega
      simp only [around,magnitude_pack false (sqrtNearest (value x)) hm31,if_pos hm] at he
      cases (Option.some.inj he)
      exact ⟨hf,ha,neighbors_finite false _ hm,sqrt_neighbors_nonnegative _ ha hmax⟩
    · have hs1 : sign x=true := by cases h : sign x <;> simp_all
      rw [sqrt_negative_finite x hf hs1 hz0] at he
      change around quietNaN=some e at he
      rw [around_quietNaN] at he
      cases he

theorem finite_value_zero_iff (x : Bits) (hf : exponent x < 255) :
    value x=0 ↔ isZero x=true := by
  have hm : magnitudeRat (magnitude x)=0 ↔ magnitude x=0 := by
    constructor
    · intro h
      exact magnitudeRat_strictMono.injective (h.trans magnitudeRat_zero.symm)
    · intro h
      rw [h,magnitudeRat_zero]
  cases hs : sign x <;> simp [value,toRat,show exponent x ≠ 255 by omega,hs,isZero,hm]

end MtlxSpec.Binary32
