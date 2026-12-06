import MtlxSpec.Binary32Enclosure

/-!
# Compositional outward binary32 interval arithmetic
The scalar enclosure theorems are lifted to entire real intervals. Every
accepted endpoint is finite; input intervals are checked for ordering, and
reciprocal/division reject intervals containing zero.
-/
namespace MtlxSpec.Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def Enclosure.WellFormed (a : Enclosure) : Prop :=
  a.Finite ∧ value a.lower ≤ value a.upper

instance (a : Enclosure) : Decidable a.WellFormed := inferInstanceAs
  (Decidable ((exponent a.lower < 255 ∧ exponent a.upper < 255) ∧ value a.lower ≤ value a.upper))

theorem Enclosure.wellFormed_of_contains (a : Enclosure) (x : ℝ) (h : a.Contains x) : a.WellFormed :=
  ⟨h.1,(Rat.cast_le (K := ℝ)).1 (h.2.1.trans h.2.2)⟩

def mergeBounds (lower upper : Option Enclosure) : Option Enclosure := do
  let l ← lower
  let u ← upper
  pure ⟨l.lower,u.upper⟩

theorem mergeBounds_eq_some (l u : Option Enclosure) (e : Enclosure) :
    mergeBounds l u=some e ↔ ∃ p q, l=some p ∧ u=some q ∧ e=⟨p.lower,q.upper⟩ := by
  cases l <;> cases u <;> simp [mergeBounds,eq_comm]

theorem mergeBounds_sound (l u : Option Enclosure) (e : Enclosure) (x y z : ℝ)
    (he : mergeBounds l u=some e)
    (hl : ∀ p, l=some p → p.Contains x) (hu : ∀ q, u=some q → q.Contains y)
    (hx : x ≤ z) (hy : z ≤ y) : e.Contains z := by
  obtain ⟨p,q,hp,hq,rfl⟩ := (mergeBounds_eq_some l u e).1 he
  have hpl := hl p hp
  have hqu := hu q hq
  exact ⟨⟨hpl.1.1,hqu.1.2⟩,hpl.2.1.trans hx,hy.trans hqu.2.2⟩

def rangePoint (x : Bits) : Option Enclosure :=
  if exponent x < 255 then some ⟨x,x⟩ else none

def rangeAdd (a b : Enclosure) : Option Enclosure :=
  if a.WellFormed ∧ b.WellFormed then
    mergeBounds (boundAdd a.lower b.lower) (boundAdd a.upper b.upper) else none

def rangeSub (a b : Enclosure) : Option Enclosure :=
  if a.WellFormed ∧ b.WellFormed then
    mergeBounds (boundSub a.lower b.upper) (boundSub a.upper b.lower) else none

def rangeNeg (a : Enclosure) : Option Enclosure :=
  if a.WellFormed then some ⟨negate a.upper,negate a.lower⟩ else none

theorem rangePoint_sound (x : Bits) (e : Enclosure) (he : rangePoint x=some e) :
    exponent x < 255 ∧ e.Contains (value x:ℝ) := by
  unfold rangePoint at he
  split_ifs at he with h
  cases (Option.some.inj he)
  exact ⟨h,⟨h,h⟩,le_rfl,le_rfl⟩

theorem rangeAdd_sound (a b e : Enclosure) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (he : rangeAdd a b=some e) : e.Contains (x+y) := by
  rw [rangeAdd,if_pos ⟨a.wellFormed_of_contains x ha,b.wellFormed_of_contains y hb⟩] at he
  apply mergeBounds_sound _ _ e _ _ (x+y) he
  · intro p hp; exact (boundAdd_sound _ _ _ hp).2.2
  · intro q hq; exact (boundAdd_sound _ _ _ hq).2.2
  · linarith [ha.2.1,hb.2.1]
  · linarith [ha.2.2,hb.2.2]

theorem rangeSub_sound (a b e : Enclosure) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (he : rangeSub a b=some e) : e.Contains (x-y) := by
  rw [rangeSub,if_pos ⟨a.wellFormed_of_contains x ha,b.wellFormed_of_contains y hb⟩] at he
  apply mergeBounds_sound _ _ e _ _ (x-y) he
  · intro p hp; exact (boundSub_sound _ _ _ hp).2.2
  · intro q hq; exact (boundSub_sound _ _ _ hq).2.2
  · linarith [ha.2.1,hb.2.2]
  · linarith [ha.2.2,hb.2.1]

theorem rangeNeg_sound (a e : Enclosure) (x : ℝ) (ha : a.Contains x)
    (he : rangeNeg a=some e) : e.Contains (-x) := by
  rw [rangeNeg,if_pos (a.wellFormed_of_contains x ha)] at he
  cases (Option.some.inj he)
  have hlu := value_negate a.upper ha.1.2
  have hll := value_negate a.lower ha.1.1
  refine ⟨⟨by simpa only [exponent_negate] using ha.1.2,
    by simpa only [exponent_negate] using ha.1.1⟩,?_,?_⟩
  · simpa only [hlu,Rat.cast_neg] using neg_le_neg ha.2.2
  · simpa only [hll,Rat.cast_neg] using neg_le_neg ha.2.1

/-- An affine function bounded at both endpoints is bounded throughout. -/
theorem affine_segment_bounds (a b x k l u : ℝ) (hx : a ≤ x ∧ x ≤ b)
    (ha : l ≤ k*a ∧ k*a ≤ u) (hb : l ≤ k*b ∧ k*b ≤ u) : l ≤ k*x ∧ k*x ≤ u := by
  by_cases hk : 0 ≤ k
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left hx.1 hk),
      (mul_le_mul_of_nonneg_left hx.2 hk).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge hk)),
      (mul_le_mul_of_nonpos_left hx.1 (le_of_not_ge hk)).trans ha.2⟩

theorem product_rectangle_bounds (a b c d x y l u : ℝ)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hac : l ≤ a*c ∧ a*c ≤ u) (had : l ≤ a*d ∧ a*d ≤ u)
    (hbc : l ≤ b*c ∧ b*c ≤ u) (hbd : l ≤ b*d ∧ b*d ≤ u) : l ≤ x*y ∧ x*y ≤ u := by
  have ha := affine_segment_bounds c d y a l u hy hac had
  have hb := affine_segment_bounds c d y b l u hy hbc hbd
  simpa only [mul_comm] using affine_segment_bounds a b x y l u hx
    (by simpa only [mul_comm] using ha) (by simpa only [mul_comm] using hb)

def lowerBits (x y : Bits) : Bits := if value x ≤ value y then x else y
def upperBits (x y : Bits) : Bits := if value y ≤ value x then x else y

theorem lowerBits_le_left (x y : Bits) : value (lowerBits x y) ≤ value x := by
  unfold lowerBits
  split_ifs with h <;> simp_all <;> linarith

theorem lowerBits_le_right (x y : Bits) : value (lowerBits x y) ≤ value y := by
  unfold lowerBits
  split_ifs with h <;> simp_all <;> linarith

theorem le_upperBits_left (x y : Bits) : value x ≤ value (upperBits x y) := by
  unfold upperBits
  split_ifs with h <;> simp_all <;> linarith

theorem le_upperBits_right (x y : Bits) : value y ≤ value (upperBits x y) := by
  unfold upperBits
  split_ifs with h <;> simp_all <;> linarith

def hull (a b : Enclosure) : Enclosure :=
  ⟨lowerBits a.lower b.lower,upperBits a.upper b.upper⟩

theorem hull_finite (a b : Enclosure) (ha : a.Finite) (hb : b.Finite) : (hull a b).Finite := by
  unfold hull Enclosure.Finite lowerBits upperBits
  split_ifs <;> constructor <;> first | exact ha.1 | exact ha.2 | exact hb.1 | exact hb.2

theorem hull_contains_left (a b : Enclosure) (x : ℝ) (ha : a.Contains x) (hb : b.Finite) :
    (hull a b).Contains x := by
  exact ⟨hull_finite a b ha.1 hb,
    ((Rat.cast_le (K := ℝ)).2 (lowerBits_le_left a.lower b.lower)).trans ha.2.1,
    ha.2.2.trans ((Rat.cast_le (K := ℝ)).2 (le_upperBits_left a.upper b.upper))⟩

theorem hull_contains_right (a b : Enclosure) (x : ℝ) (ha : a.Finite) (hb : b.Contains x) :
    (hull a b).Contains x := by
  exact ⟨hull_finite a b ha hb.1,
    ((Rat.cast_le (K := ℝ)).2 (lowerBits_le_right a.lower b.lower)).trans hb.2.1,
    hb.2.2.trans ((Rat.cast_le (K := ℝ)).2 (le_upperBits_right a.upper b.upper))⟩

def rangeMul (a b : Enclosure) : Option Enclosure :=
  if a.WellFormed ∧ b.WellFormed then do
    let p ← boundMul a.lower b.lower
    let q ← boundMul a.lower b.upper
    let r ← boundMul a.upper b.lower
    let s ← boundMul a.upper b.upper
    pure (hull (hull p q) (hull r s))
  else none

theorem bindSome_exists {A B : Type} (a : Option A) (f : A → Option B) (b : B)
    (h : a.bind f=some b) : ∃ x, a=some x ∧ f x=some b := by
  cases a with
  | none => simp at h
  | some x => exact ⟨x,rfl,h⟩

theorem rangeMul_sound (a b e : Enclosure) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (he : rangeMul a b=some e) : e.Contains (x*y) := by
  rw [rangeMul,if_pos ⟨a.wellFormed_of_contains x ha,b.wellFormed_of_contains y hb⟩] at he
  obtain ⟨p,hp,he⟩ := bindSome_exists _ _ _ he
  obtain ⟨q,hq,he⟩ := bindSome_exists _ _ _ he
  obtain ⟨r,hr,he⟩ := bindSome_exists _ _ _ he
  obtain ⟨s,hs,he⟩ := bindSome_exists _ _ _ he
  change some (hull (hull p q) (hull r s))=some e at he
  cases (Option.some.inj he)
  have pp := (boundMul_sound _ _ _ hp).2.2
  have pq := (boundMul_sound _ _ _ hq).2.2
  have pr := (boundMul_sound _ _ _ hr).2.2
  have ps := (boundMul_sound _ _ _ hs).2.2
  have hleft := hull_finite p q pp.1 pq.1
  have hright := hull_finite r s pr.1 ps.1
  have hp0 := hull_contains_left (hull p q) (hull r s) _ (hull_contains_left p q _ pp pq.1) hright
  have hq0 := hull_contains_left (hull p q) (hull r s) _ (hull_contains_right p q _ pp.1 pq) hright
  have hr0 := hull_contains_right (hull p q) (hull r s) _ hleft (hull_contains_left r s _ pr ps.1)
  have hs0 := hull_contains_right (hull p q) (hull r s) _ hleft (hull_contains_right r s _ pr.1 ps)
  exact ⟨hp0.1,product_rectangle_bounds _ _ _ _ x y _ _ ha.2 hb.2 hp0.2 hq0.2 hr0.2 hs0.2⟩

def oneBits : Bits := 0x3f800000

theorem oneBits_value : value oneBits=1 := by
  norm_num [oneBits,value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

def rangeInv (a : Enclosure) : Option Enclosure :=
  if a.WellFormed ∧ (0 < value a.lower ∨ value a.upper < 0) then
    mergeBounds (boundDiv oneBits a.upper) (boundDiv oneBits a.lower) else none

def rangeDiv (a b : Enclosure) : Option Enclosure := do
  let inv ← rangeInv b
  rangeMul a inv

def rangeSqrt (a : Enclosure) : Option Enclosure :=
  if a.WellFormed ∧ 0 ≤ value a.lower then
    mergeBounds (boundSqrt a.lower) (boundSqrt a.upper) else none

theorem rangeInv_sound (a e : Enclosure) (x : ℝ) (ha : a.Contains x)
    (he : rangeInv a=some e) : x ≠ 0 ∧ e.Contains (1/x) := by
  unfold rangeInv at he
  split_ifs at he with h
  have hbound : 1/(value a.upper:ℝ) ≤ 1/x ∧ 1/x ≤ 1/(value a.lower:ℝ) := by
    rcases h.2 with hp | hn
    · have hl : (0:ℝ) < (value a.lower:ℝ) := by exact_mod_cast hp
      have hx : 0 < x := hl.trans_le ha.2.1
      exact ⟨one_div_le_one_div_of_le hx ha.2.2,one_div_le_one_div_of_le hl ha.2.1⟩
    · have hu : (value a.upper:ℝ) < (0:ℝ) := by exact_mod_cast hn
      have hx : x < 0 := ha.2.2.trans_lt hu
      exact ⟨one_div_le_one_div_of_neg_of_le hu ha.2.2,one_div_le_one_div_of_neg_of_le hx ha.2.1⟩
  have hx : x ≠ 0 := by
    rcases h.2 with hp | hn
    · have hl : (0:ℝ) < (value a.lower:ℝ) := by exact_mod_cast hp
      linarith [ha.2.1]
    · have hu : (value a.upper:ℝ) < (0:ℝ) := by exact_mod_cast hn
      linarith [ha.2.2]
  refine ⟨hx,?_⟩
  apply mergeBounds_sound _ _ e _ _ (1/x) he
  · intro p hp
    simpa only [oneBits_value,Rat.cast_one] using (boundDiv_sound _ _ _ hp).2.2.2
  · intro q hq
    simpa only [oneBits_value,Rat.cast_one] using (boundDiv_sound _ _ _ hq).2.2.2
  · exact hbound.1
  · exact hbound.2

theorem rangeDiv_sound (a b e : Enclosure) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) (he : rangeDiv a b=some e) :
    y ≠ 0 ∧ e.Contains (x/y) := by
  obtain ⟨inv,hi,he⟩ := bindSome_exists _ _ _ he
  have hInv := rangeInv_sound b inv y hb hi
  have hMul := rangeMul_sound a inv e x (1/y) ha hInv.2 he
  exact ⟨hInv.1,by simpa only [div_eq_mul_inv,one_mul] using hMul⟩

theorem rangeSqrt_sound (a e : Enclosure) (x : ℝ) (ha : a.Contains x)
    (he : rangeSqrt a=some e) : 0 ≤ x ∧ e.Contains (Real.sqrt x) := by
  unfold rangeSqrt at he
  split_ifs at he with h
  have hx : 0 ≤ x := ((Rat.cast_nonneg (K := ℝ)).2 h.2).trans ha.2.1
  refine ⟨hx,?_⟩
  apply mergeBounds_sound _ _ e _ _ (Real.sqrt x) he
  · intro p hp; exact (boundSqrt_sound _ _ hp).2.2
  · intro q hq; exact (boundSqrt_sound _ _ hq).2.2
  · exact Real.sqrt_le_sqrt ha.2.1
  · exact Real.sqrt_le_sqrt ha.2.2

def rangeChecked (a : Enclosure) : Option Enclosure := if a.WellFormed then some a else none

def rangeSign (a : Enclosure) : Nat :=
  if a.WellFormed then if value a.upper ≤ 0 then 1 else if 0 < value a.lower then 2 else 0 else 0

theorem rangeSign_nonpositive (a : Enclosure) (h : rangeSign a=1) : a.WellFormed ∧ value a.upper ≤ 0 := by
  unfold rangeSign at h
  split_ifs at h <;> simp_all

theorem rangeSign_positive (a : Enclosure) (h : rangeSign a=2) : a.WellFormed ∧ 0 < value a.lower := by
  unfold rangeSign at h
  split_ifs at h <;> simp_all

end MtlxSpec.Binary32
