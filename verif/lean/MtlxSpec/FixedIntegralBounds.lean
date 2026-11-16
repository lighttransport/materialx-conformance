import MtlxSpec.GgxNormalCertificate

/-!
# Outward fixed-point integral accumulation
The 2^-48 grid turns per-cell rational enclosures into exact integer sums.
Quantization widens each side by less than one unit per cell. This is not a
native BSDF roundoff reserve: it bounds the accumulation/encoding error only.
-/
namespace MtlxSpec.Certified
set_option maxHeartbeats 1000000

def fixedScale : Rat := 281474976710656

theorem fixedScale_pos : 0 < fixedScale := by norm_num [fixedScale]

def fixedFloor (q : Rat) : Int := Int.floor (q*fixedScale)
def fixedCeil (q : Rat) : Int := Int.ceil (q*fixedScale)
def fixedValue (n : Int) : Rat := (n:Rat)/fixedScale

theorem fixedValue_add (a b : Int) : fixedValue (a+b)=fixedValue a+fixedValue b := by
  simp [fixedValue,add_div]

theorem fixedFloor_le (q : Rat) : fixedValue (fixedFloor q) ≤ q := by
  rw [fixedValue,div_le_iff₀ fixedScale_pos]
  exact Int.floor_le _

theorem fixedFloor_error (q : Rat) : q < fixedValue (fixedFloor q)+1/fixedScale := by
  have h : q*fixedScale < (fixedFloor q:Rat)+1 := by
    exact Int.lt_floor_add_one _
  unfold fixedValue
  rw [← add_div,lt_div_iff₀ fixedScale_pos]
  exact h

theorem fixedCeil_ge (q : Rat) : q ≤ fixedValue (fixedCeil q) := by
  rw [fixedValue,le_div_iff₀ fixedScale_pos]
  exact Int.le_ceil _

theorem fixedCeil_error (q : Rat) : fixedValue (fixedCeil q) < q+1/fixedScale := by
  have h : (fixedCeil q:Rat) < q*fixedScale+1 := Int.ceil_lt_add_one _
  unfold fixedValue
  rw [div_lt_iff₀ fixedScale_pos]
  have hi : (q+1/fixedScale)*fixedScale=q*fixedScale+1 := by field_simp [fixedScale_pos.ne']
  rwa [hi]

theorem fixedFloor_nonneg (q : Rat) (hq : 0 ≤ q) : 0 ≤ fixedFloor q :=
  Int.floor_nonneg.mpr (mul_nonneg hq fixedScale_pos.le)
theorem fixedCeil_nonneg (q : Rat) (hq : 0 ≤ q) : 0 ≤ fixedCeil q :=
  Int.ceil_nonneg (mul_nonneg hq fixedScale_pos.le)

structure FixedIntegralBounds where
  lower : Int
  upper : Int
  deriving Repr, DecidableEq

def FixedIntegralBounds.ofRational (b : IntegralBounds) : FixedIntegralBounds :=
  ⟨fixedFloor b.lower,fixedCeil b.upper⟩
def FixedIntegralBounds.toRational (b : FixedIntegralBounds) : IntegralBounds :=
  ⟨fixedValue b.lower,fixedValue b.upper⟩
def FixedIntegralBounds.add (a b : FixedIntegralBounds) : FixedIntegralBounds :=
  ⟨a.lower+b.lower,a.upper+b.upper⟩
def FixedIntegralBounds.widthAccepted (b : FixedIntegralBounds) : Prop :=
  b.lower ≤ b.upper ∧ 5000*(b.upper-b.lower) ≤ 281474976710656
instance (b : FixedIntegralBounds) : Decidable b.widthAccepted := inferInstanceAs (Decidable (_ ∧ _))

theorem FixedIntegralBounds.ofRational_contains (b : IntegralBounds) (x : ℝ) (hb : b.Contains x) :
    (FixedIntegralBounds.ofRational b).toRational.Contains x := by
  have hl : (fixedValue (fixedFloor b.lower):ℝ) ≤ (b.lower:ℝ) := by exact_mod_cast fixedFloor_le b.lower
  have hu : (b.upper:ℝ) ≤ (fixedValue (fixedCeil b.upper):ℝ) := by exact_mod_cast fixedCeil_ge b.upper
  exact ⟨hl.trans hb.1,hb.2.trans hu⟩

theorem FixedIntegralBounds.add_toRational (a b : FixedIntegralBounds) :
    (a.add b).toRational=a.toRational.add b.toRational := by
  cases a;cases b
  simp [FixedIntegralBounds.add,FixedIntegralBounds.toRational,IntegralBounds.add,fixedValue,add_div]

theorem FixedIntegralBounds.width_sound (b : FixedIntegralBounds) (hb : b.widthAccepted) :
    (b.toRational.upper:ℝ)-(b.toRational.lower:ℝ) ≤ (1:ℝ)/5000 := by
  have h : (5000:Rat)*((b.upper:Rat)-(b.lower:Rat)) ≤ fixedScale := by
    unfold fixedScale
    exact_mod_cast hb.2
  have hs := fixedScale_pos
  have hw : fixedValue b.upper-fixedValue b.lower ≤ (1:Rat)/5000 := by
    unfold fixedValue
    rw [← sub_div,div_le_iff₀ hs]
    nlinarith
  have hr : ((fixedValue b.upper-fixedValue b.lower:Rat):ℝ) ≤ ((1/5000:Rat):ℝ) := by exact_mod_cast hw
  simpa only [FixedIntegralBounds.toRational,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hr

def fixedSum : List IntegralBounds → FixedIntegralBounds
  | [] => ⟨0,0⟩
  | b::rest => (FixedIntegralBounds.ofRational b).add (fixedSum rest)
def rationalSum : List IntegralBounds → IntegralBounds
  | [] => ⟨0,0⟩
  | b::rest => b.add (rationalSum rest)

theorem fixedSum_outward (cells : List IntegralBounds) :
    (fixedSum cells).toRational.lower ≤ (rationalSum cells).lower ∧
    (rationalSum cells).upper ≤ (fixedSum cells).toRational.upper := by
  induction cells with
  | nil => norm_num [fixedSum,rationalSum,FixedIntegralBounds.toRational,fixedValue]
  | cons b rest ih =>
    simp only [fixedSum,rationalSum,FixedIntegralBounds.add_toRational,IntegralBounds.add]
    exact ⟨add_le_add (fixedFloor_le b.lower) ih.1,add_le_add (fixedCeil_ge b.upper) ih.2⟩

theorem fixedSum_error (cells : List IntegralBounds) :
    (rationalSum cells).lower-(cells.length:Rat)/fixedScale ≤ (fixedSum cells).toRational.lower ∧
    (fixedSum cells).toRational.upper ≤ (rationalSum cells).upper+(cells.length:Rat)/fixedScale := by
  induction cells with
  | nil => norm_num [fixedSum,rationalSum,FixedIntegralBounds.toRational,fixedValue]
  | cons b rest ih =>
    have hl := fixedFloor_error b.lower
    have hu := fixedCeil_error b.upper
    simp only [fixedSum,rationalSum,FixedIntegralBounds.add_toRational,IntegralBounds.add,List.length_cons,Nat.cast_add,Nat.cast_one,add_div,FixedIntegralBounds.ofRational,FixedIntegralBounds.toRational,FixedIntegralBounds.add,fixedValue_add]
    simp only [FixedIntegralBounds.toRational] at ih
    constructor <;> linarith [ih.1,ih.2]

def fixedClippedValue (x : Binary32.Bits) (shift cap : Nat) : Rat :=
  min ((cap:Rat)/fixedScale) (max 0 (Binary32.value x/(2:Rat)^shift))

def quantizeFixedFloat (x : Binary32.Bits) (shift cap : Nat) : Option FixedIntegralBounds :=
  if Binary32.exponent x < 255 ∧ shift ≤ 46 ∧ cap ≤ 281474976710656 then
    some (FixedIntegralBounds.ofRational ⟨fixedClippedValue x shift cap,fixedClippedValue x shift cap⟩)
  else none

theorem fixedClippedValue_range (x : Binary32.Bits) (shift cap : Nat) :
    0 ≤ fixedClippedValue x shift cap ∧ fixedClippedValue x shift cap ≤ (cap:Rat)/fixedScale := by
  exact ⟨le_min (div_nonneg (Nat.cast_nonneg _) fixedScale_pos.le) (le_max_left _ _),min_le_left _ _⟩

theorem quantizeFixedFloat_bounds (x : Binary32.Bits) (shift cap : Nat) (out : FixedIntegralBounds)
    (h : quantizeFixedFloat x shift cap=some out) :
    0 ≤ out.lower ∧ out.lower ≤ out.upper ∧ out.upper ≤ (cap:Int) ∧
      fixedValue out.lower ≤ fixedClippedValue x shift cap ∧
      fixedClippedValue x shift cap ≤ fixedValue out.upper := by
  unfold quantizeFixedFloat at h
  split_ifs at h
  cases Option.some.inj h
  have hq := fixedClippedValue_range x shift cap
  have hf := fixedFloor_le (fixedClippedValue x shift cap)
  have hc := fixedCeil_ge (fixedClippedValue x shift cap)
  have hfloor : fixedFloor (fixedClippedValue x shift cap) ≤ fixedCeil (fixedClippedValue x shift cap) := by
    have hh : ((fixedFloor (fixedClippedValue x shift cap):Int):Rat) ≤
        (fixedCeil (fixedClippedValue x shift cap):Rat) := by
      have hs := fixedScale_pos
      unfold fixedValue at hf hc
      exact (div_le_div_iff_of_pos_right hs).mp (hf.trans hc)
    exact_mod_cast hh
  have hceil : fixedCeil (fixedClippedValue x shift cap) ≤ (cap:Int) := by
    apply Int.ceil_le.mpr
    have hh := (le_div_iff₀ fixedScale_pos).mp hq.2
    exact_mod_cast hh
  exact ⟨fixedFloor_nonneg _ hq.1,hfloor,hceil,hf,hc⟩

def fixedCheckedAdd (a b : FixedIntegralBounds) : Option FixedIntegralBounds :=
  if 0 ≤ a.lower ∧ a.lower ≤ a.upper ∧ 0 ≤ b.lower ∧ b.lower ≤ b.upper ∧
      a.upper+b.upper ≤ 18446744073709551615 then some (a.add b) else none

theorem fixedCheckedAdd_sound (a b out : FixedIntegralBounds) (x y : ℝ)
    (ha : a.toRational.Contains x) (hb : b.toRational.Contains y)
    (h : fixedCheckedAdd a b=some out) :
    out.toRational.Contains (x+y) ∧ 0 ≤ out.lower ∧ out.lower ≤ out.upper ∧
      out.upper ≤ 18446744073709551615 := by
  unfold fixedCheckedAdd at h
  split_ifs at h with hd
  cases Option.some.inj h
  refine ⟨?_,add_nonneg hd.1 hd.2.2.1,add_le_add hd.2.1 hd.2.2.2.1,hd.2.2.2.2⟩
  rw [FixedIntegralBounds.add_toRational]
  exact IntegralBounds.add_sound _ _ _ _ ha hb

theorem fixedWidthAccepted_integer_iff (b : FixedIntegralBounds) :
    b.widthAccepted ↔ b.lower ≤ b.upper ∧ b.upper-b.lower ≤ 56294995342 := by
  unfold FixedIntegralBounds.widthAccepted
  omega

end MtlxSpec.Certified
