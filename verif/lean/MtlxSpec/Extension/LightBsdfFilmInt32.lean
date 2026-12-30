import MtlxSpec.Extension.LightBsdfFilmGuard

/-! EXT-SUPPORT: EXT-004 — signed 32-bit ranges for lb_critical_q2.
The wide numerator and V are mathematical values, never scalar temporaries. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Radix
set_option autoImplicit false
set_option maxHeartbeats 1200000

def I32 (x : ℤ) : Prop := -2^31 ≤ x ∧ x < 2^31

def Within (xs : List ℤ) (lo hi : ℤ) : Prop :=
  ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi

theorem index_limits (i n : ℤ) (h : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23) :
    ∀ x ∈ [i,n,i-n,i+n], 0 ≤ x ∧ x < 512^3 ∧ I32 x := by
  intro x hx
  simp at hx
  unfold I32
  omega

theorem loop_limits (j k : ℕ) :
    (j < 3 → 9*j < 32 ∧ (k < 4 → j+k < 7) ∧ (k < 3 → 8+j+k < 14)) ∧
    (j < 7 → k < 7 → j+k < 14) ∧
    (j < 6 → j+1 < 7) ∧ (j < 13 → j+1 < 14) := by omega

theorem digit_product (x y : ℤ) (hx : 0 ≤ x ∧ x ≤ 511) (hy : 0 ≤ y ∧ y ≤ 511) :
    0 ≤ x*y ∧ x*y ≤ 511^2 ∧ I32 (x*y) := by
  have := mul_le_mul hx.2 hy.2 hy.1 (by norm_num)
  have := mul_nonneg hx.1 hy.1
  unfold I32
  omega

private theorem plus_range {xs ys : List ℤ} {a b c d : ℤ}
    (hx : Within xs a b) (hy : Within ys c d)
    (ha : a ≤ 0 ∧ 0 ≤ b) (hc : c ≤ 0 ∧ 0 ≤ d) :
    Within (plus xs ys) (a+c) (b+d) := by
  unfold Within at *
  induction xs generalizing ys with
  | nil =>
    intro x h
    have := hy x h
    omega
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hx
    cases ys with
    | nil =>
      intro z hz
      obtain rfl | h := List.mem_cons.mp hz
      · omega
      have := hx.2 z h
      omega
    | cons y ys =>
      rw [List.forall_mem_cons] at hy
      rw [plus,List.forall_mem_cons]
      exact ⟨by omega,ih hx.2 hy.2⟩

theorem conv_range {xs ys : List ℤ} (hx : Within xs 0 511) (hy : Within ys 0 511) :
    Within (conv xs ys) 0 (xs.length*511^2) := by
  induction xs with
  | nil =>
    intro z hz
    rw [conv,List.mem_replicate] at hz
    simp [hz.2]
  | cons x xs ih =>
    rw [Within,List.forall_mem_cons] at hx
    have row : Within (ys.map (x * ·)) 0 (511^2) := by
      intro z hz
      obtain ⟨y,h,rfl⟩ := List.mem_map.mp hz
      have t := digit_product x y hx.1 (hy y h)
      exact ⟨t.1,t.2.1⟩
    have tail : Within (0 :: conv xs ys) 0 (xs.length*511^2) := by
      rw [Within,List.forall_mem_cons]
      exact ⟨⟨le_rfl,by positivity⟩,ih hx.2⟩
    rw [conv,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact plus_range row tail (by norm_num) ⟨le_rfl,by positivity⟩

/-- Each outer row contributes at most once to any given output slot.
This covers partial sums in any order, including the subtracting loop. -/
theorem partial_sum (xs : List ℤ) (h : Within xs 0 (511^2)) :
    0 ≤ xs.sum ∧ xs.sum ≤ (xs.length:ℤ)*511^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Within,List.forall_mem_cons] at h
    have := ih h.2
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem accumulator (pos neg : List ℤ) (hp : Within pos 0 (511^2))
    (hn : Within neg 0 (511^2)) (lp : pos.length ≤ 7) (ln : neg.length ≤ 3) :
    I32 (pos.sum-neg.sum) := by
  have := partial_sum pos hp
  have := partial_sum neg hn
  unfold I32
  omega

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. A carry into the current
slot, followed by a nonnegative biased right shift except at the top. -/
def SafeNorm (bias : ℤ) : List ℤ → ℤ → Prop
  | [], _ => True
  | [x], c => I32 (x+c)
  | x :: y :: xs, c =>
    let b := x+c+512*bias
    I32 (x+c) ∧ 0 ≤ b ∧ I32 b ∧ I32 (b/512-bias) ∧
      SafeNorm bias (y::xs) (b/512-bias)

theorem norm_unsigned (xs : List ℤ) (c : ℤ) (hx : Within xs 0 (3*511^2))
    (hc : 0 ≤ c ∧ c ≤ 1536) : SafeNorm 0 xs c := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    rw [Within,List.forall_mem_cons] at hx
    cases xs with
    | nil => rw [SafeNorm,I32]; omega
    | cons y ys =>
      rw [SafeNorm]
      exact ⟨by unfold I32; omega,by omega,by unfold I32; omega,
        by unfold I32; omega,ih _ hx.2 (by omega)⟩

theorem norm_signed (xs : List ℤ) (c : ℤ) (hx : Within xs (-3*511^2) (7*511^2))
    (hc : -4096 ≤ c ∧ c ≤ 4096) : SafeNorm 8192 xs c := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    rw [Within,List.forall_mem_cons] at hx
    cases xs with
    | nil => rw [SafeNorm,I32]; omega
    | cons y ys =>
      have h := critical_carry_bounds x c hx.1 hc
      dsimp at h
      rw [SafeNorm]
      exact ⟨by unfold I32; omega,h.1.1,by unfold I32; omega,
        by unfold I32; omega,ih _ hx.2 h.2⟩

/-- The final slot has no mask. Bound it from the value represented by
the entire array, including the incoming carry. -/
theorem normalized_range (xs : List ℤ) (bias c : ℤ)
    (hv : 0 ≤ V xs + c ∧ V xs + c < 512^xs.length) :
    Within (norm bias xs c) 0 511 := by
  induction xs generalizing c with
  | nil => simp [Within,norm]
  | cons x xs ih =>
    rw [List.length_cons,pow_succ] at hv
    change 0 ≤ x+512*V xs+c ∧ x+512*V xs+c < _ at hv
    cases xs with
    | nil =>
      simp [V,criticalValue] at hv
      simp [Within,norm]
      omega
    | cons y ys =>
      rw [norm,Within,List.forall_mem_cons]
      exact ⟨by omega,ih _ (by omega)⟩

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. All intermediates in the
magnitude loop, including the input to the final shift. -/
def SafeEmit (s : ℤ) : List ℤ → ℤ → Prop
  | [], _ => True
  | x :: xs, c =>
    let d := 512+s*x+c
    I32 (s*x) ∧ I32 (512+s*x) ∧ 0 ≤ d ∧ I32 d ∧ I32 (d/512-1) ∧
      SafeEmit s xs (d/512-1)

theorem safe_magnitude (xs : List ℤ) (bias k s c : ℤ) (hs : s = 1 ∨ s = -1)
    (hc : -1 ≤ c ∧ c ≤ 0)
    (hv : 0 ≤ s * V (norm bias xs k) + c ∧
      s * V (norm bias xs k) + c < 512^xs.length) :
    SafeEmit s (norm bias xs k) c := by
  induction xs generalizing k c with
  | nil => simp [norm,SafeEmit]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [norm,V,criticalValue,mul_zero,add_zero,List.length_singleton,pow_one] at hv
      simp only [norm,SafeEmit,I32,and_true]
      omega
    | cons y ys =>
      let d := (x+k+512*bias)%512
      let t := (x+k+512*bias)/512-bias
      have hd : -511 ≤ s*d ∧ s*d ≤ 511 := by
        rcases hs with rfl | rfl <;> simp [d] <;> omega
      rw [norm,List.length_cons,pow_succ] at hv
      change 0 ≤ s*(d+512*V (norm bias (y::ys) t))+c ∧
        s*(d+512*V (norm bias (y::ys) t))+c < _ at hv
      rw [mul_add,show s*(512*V (norm bias (y::ys) t)) =
        512*(s*V (norm bias (y::ys) t)) by ring] at hv
      rw [norm,SafeEmit]
      have hnext := ih t ((512+s*d+c)/512-1) (by omega) (by omega)
      unfold d at hd
      exact ⟨by unfold I32; omega,by unfold I32; omega,by omega,
        by unfold I32; omega,by unfold I32; omega,hnext⟩

private theorem first_pass (i c : ℤ) (hi : 0 ≤ i ∧ i ≤ 3*2^23) (hc : 0 ≤ c ∧ c < 2^36) :
    let p := conv (digits 3 i) (digits 4 c)
    SafeNorm 0 p 0 ∧ Within (norm 0 p 0) 0 511 ∧ (norm 0 p 0).length = 7 := by
  obtain ⟨ai,li⟩ := digits_ok 3 i (by omega)
  obtain ⟨ac,lc⟩ := digits_ok 4 c (by omega)
  let p := conv (digits 3 i) (digits 4 c)
  have h := conv_range (xs := digits 3 i) (ys := digits 4 c)
    (emit_range _ _ _) (emit_range _ _ _)
  rw [li] at h
  have len : p.length = 7 := by unfold p; rw [(conv_ok _ _).2,li,lc]
  have hv : V p = i*c := by unfold p; rw [(conv_ok _ _).1,ai,ac]
  refine ⟨norm_unsigned _ _ h (by norm_num),normalized_range p 0 0 ?_,?_⟩
  · rw [len,hv,add_zero]
    exact ⟨mul_nonneg hi.1 hc.1,
      lt_of_le_of_lt (mul_le_mul hi.2 hc.2.le hc.1 (by norm_num)) (by norm_num)⟩
  · exact (norm_ok 0 p 0 (List.ne_nil_of_length_pos (by omega))).2.trans len

private theorem difference_range (p : List ℤ) (i n : ℤ) (hp : Within p 0 511)
    (hl : p.length = 7) :
    let t := conv (digits 3 (i-n)) (digits 3 (i+n))
    Within (plus (conv p p) (List.replicate 8 0 ++ t.map ((-1:ℤ) * ·))) (-3*511^2) (7*511^2) := by
  have h := conv_range hp hp
  rw [hl] at h
  let t := conv (digits 3 (i-n)) (digits 3 (i+n))
  have ht := conv_range (xs := digits 3 (i-n)) (ys := digits 3 (i+n))
    (emit_range _ _ _) (emit_range _ _ _)
  have len : (digits 3 (i-n)).length = 3 := by simp [digits,emit]
  rw [len] at ht
  have hd : Within (List.replicate 8 0 ++ t.map ((-1:ℤ) * ·)) (-3*511^2) 0 := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rw [(List.mem_replicate.mp hz).2]; norm_num
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have := ht x hx
    omega
  simpa using plus_range h hd (by norm_num) (by norm_num)

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Safety obligations on the
intermediates of both normalization passes and the magnitude loop. -/
def SafeStack (i n c : ℤ) : Prop :=
    let raw := conv (digits 3 i) (digits 4 c)
    let p := norm 0 raw 0
    let t := conv (digits 3 (i-n)) (digits 3 (i+n))
    let z := plus (conv p p) (List.replicate 8 0 ++ t.map ((-1:ℤ) * ·))
    let ds := norm 8192 z 0
    SafeNorm 0 raw 0 ∧ Within p 0 511 ∧ Within z (-3*511^2) (7*511^2) ∧
      SafeNorm 8192 z 0 ∧ SafeEmit (if high ds < 0 then -1 else 1) ds 0

/-- Both carry passes and the magnitude conversion are safe for every
encoded input in range. C and GLSL store c as four digits, never as int32. -/
theorem stack_int32 (i n c : ℤ) (hi : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23)
    (hc : 0 ≤ c ∧ c < 2^36) : SafeStack i n c := by
  unfold SafeStack
  obtain ⟨hp,hq,hl⟩ := first_pass i c (by omega) hc
  have hz := difference_range _ i n hq hl
  refine ⟨hp,hq,hz,norm_signed _ _ hz (by omega),?_⟩
  obtain ⟨hv,len⟩ := signed_ok i n c hi hc
  let ds := signed i n c
  let s : ℤ := if high ds < 0 then -1 else 1
  have he : s * V ds + 0 = |criticalCode i n c| := by
    unfold s ds
    simp only [signed_neg,hv]
    split
    · rename_i h
      simp [abs_of_neg h]
    · rename_i h
      simp [abs_of_nonneg (le_of_not_gt h)]
  have bound : 0 ≤ s * V ds + 0 ∧ s * V ds + 0 < 512^ds.length := by
    rw [he,show ds.length = 14 from len]
    exact ⟨abs_nonneg _,fits i n c hi hc⟩
  change SafeEmit s ds 0
  unfold ds signed
  dsimp only
  apply safe_magnitude _ 8192 0 s 0 (by unfold s; split <;> simp) (by omega)
  have length_eq (zs : List ℤ) : (norm 8192 zs 0).length = zs.length := by
    by_cases h : zs = []
    · simp [h,norm]
    exact (norm_ok _ _ _ h).2
  unfold ds signed at bound
  dsimp only at bound
  rw [length_eq] at bound
  exact bound

/-- For any subset of loop iterations targeting one slot, the outer
index identifies the inner one uniquely. This includes every prefix. -/
theorem slot_count (pairs : Finset (ℕ × ℕ)) (rows slot offset : ℕ)
    (h : ∀ p ∈ pairs, p.1 < rows ∧ offset+p.1+p.2 = slot) :
    pairs.card ≤ rows := by
  have sub : Set.MapsTo Prod.fst (↑pairs : Set (ℕ × ℕ)) (↑(Finset.range rows) : Set ℕ) :=
    fun p hp => Finset.mem_range.mpr (h p hp).1
  have inj : Set.InjOn Prod.fst (↑pairs : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    have := (h p hp).2
    have := (h q hq).2
    exact Prod.ext he (by omega)
  simpa using Finset.card_le_card_of_injOn Prod.fst sub inj

open MtlxSpec.Binary32 MtlxSpec.LightBsdf

/-- The floating guard supplies all integer range hypotheses, including
the four individual float-to-int cosine conversions. -/
theorem prepared_int32 (mi mn mc : ℕ)
    (hi : 1 ≤ magnitudeRat mn ∧ magnitudeRat mn < magnitudeRat mi ∧ magnitudeRat mi ≤ 3)
    (hc : 1/2^13 ≤ magnitudeRat mc ∧ magnitudeRat mc < 1) :
    let i := ⌊round32 (magnitudeRat mi*2^23)⌋
    let n := ⌊round32 (magnitudeRat mn*2^23)⌋
    let c := extract 4 (magnitudeRat mc)
    (∀ x ∈ [i,n,i-n,i+n], 0 ≤ x ∧ x < 512^3 ∧ I32 x) ∧
      SafeExtract 4 (magnitudeRat mc) ∧ SafeStack i n c := by
  dsimp only
  rw [index_shift mi ⟨hi.1.trans hi.2.1.le,hi.2.2⟩,
      index_shift mn ⟨hi.1,hi.2.1.le.trans hi.2.2⟩]
  obtain ⟨a,ha⟩ := index_grid mi (hi.1.trans hi.2.1.le)
  obtain ⟨b,hb⟩ := index_grid mn hi.1
  rw [ha,hb,Int.floor_intCast,Int.floor_intCast]
  have hab : 0 ≤ (b:ℚ) ∧ (b:ℚ) ≤ a ∧ (a:ℚ) ≤ 3*2^23 := by
    obtain ⟨h,j,k⟩ := hi
    constructor <;> [linarith; constructor <;> linarith]
  have h : 0 ≤ b ∧ b ≤ a ∧ a ≤ 3*2^23 := by exact_mod_cast hab
  refine ⟨index_limits _ _ h,cosine_digits_safe mc hc,stack_int32 _ _ _ h ?_⟩
  have he := cosine_extract mc hc
  have hx : 0 ≤ (extract 4 (magnitudeRat mc):ℚ) ∧
      (extract 4 (magnitudeRat mc):ℚ) < 2^36 := by
    constructor <;> linarith [hc.1,hc.2]
  exact_mod_cast hx

end MtlxSpec.Extension.LightBsdfFilm.F32.Radix
