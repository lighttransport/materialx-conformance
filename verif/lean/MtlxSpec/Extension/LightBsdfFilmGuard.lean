import MtlxSpec.Extension.LightBsdfFilmDigits

/-! EXT-SUPPORT: EXT-004 — input grids and critical fallback coverage. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Radix
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Positive binary32 encodings above a normal binade boundary lie on
that binade's grid, including larger exponents. -/
theorem grid (m k : ℕ) (hk : k ≤ 36)
    (h : magnitudeRat ((150-k)*8388608) ≤ magnitudeRat m) :
    ∃ a : ℤ, magnitudeRat m * 2^k = (a:ℚ) := by
  have hm := magnitudeRat_strictMono.le_iff_le.mp h
  have he : m/8388608 ≠ 0 := by omega
  refine ⟨((8388608+m%8388608 : ℕ):ℤ)*2^(m/8388608+k-150), ?_⟩
  simp only [magnitudeRat,ite_eq_right he,pow2]
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  rw [mul_assoc,← zpow_natCast (2:ℚ) k,← zpow_add₀ (by norm_num),
    show ((m/8388608:ℕ):ℤ)-150+k = ((m/8388608+k-150 : ℕ):ℤ) by omega,
    zpow_natCast]

theorem index_grid (m : ℕ) (h : 1 ≤ magnitudeRat m) :
    ∃ a : ℤ, magnitudeRat m * 2^23 = (a:ℚ) :=
  grid m 23 (by decide +kernel) (le_trans (by decide +kernel) h)

theorem cosine_grid (m : ℕ) (h : 1/2^13 ≤ magnitudeRat m) :
    ∃ a : ℤ, magnitudeRat m * 2^36 = (a:ℚ) :=
  grid m 36 (by decide +kernel) (le_trans (by decide +kernel) h)

private def err (m e : ℚ) := e + u32q*(m+e) + eta32q

private structure Bound (a x m e : ℚ) : Prop where
  size : |x| ≤ m
  diff : |a-x| ≤ e

private theorem rounded {a x m e : ℚ} (h : Bound a x m e) (hs : m+e ≤ 1000) :
    Bound (round32 a) x m (err m e) := by
  have ha : |a| ≤ m+e := by linarith [h.size,h.diff,abs_sub_abs_le_abs_sub a x]
  refine ⟨h.size,?_⟩
  unfold err
  linarith [round32_error a (lt_maxMag (ha.trans hs)),h.diff,
    mul_le_mul_of_nonneg_left ha u32q_nonneg,abs_sub_le (round32 a) a x]

/-- SPEC: LightRT lightbsdf.h lb_stack_power. A contracted product is
carried exactly into the next rounded addition or subtraction. -/
def product (fused : Bool) (x : ℚ) := if fused then x else round32 x

private theorem product_bound {a x m e : ℚ} (h : Bound a x m e)
    (hs : m+e ≤ 1000) (fused : Bool) : Bound (product fused a) x m (err m e) := by
  cases fused
  · exact rounded h hs
  · have hm := (abs_nonneg _).trans h.size
    have he := (abs_nonneg _).trans h.diff
    refine ⟨h.size,h.diff.trans ?_⟩
    unfold err
    linarith [mul_nonneg u32q_nonneg (add_nonneg hm he),eta32q_nonneg]

private theorem Bound.mul {a x m e b y n f : ℚ} (h : Bound a x m e) (g : Bound b y n f)
    (hs : m*n+(m*f+e*(n+f)) ≤ 1000) (fused : Bool := false) :
    Bound (product fused (a*b)) (x*y) (m*n) (err (m*n) (m*f+e*(n+f))) := by
  apply product_bound _ hs
  have hn := (abs_nonneg _).trans g.size
  constructor
  · rw [abs_mul]
    exact mul_le_mul h.size g.size (abs_nonneg _) ((abs_nonneg _).trans h.size)
  · have hb : |b| ≤ n+f := by linarith [g.size,g.diff,abs_sub_abs_le_abs_sub b y]
    rw [show a*b-x*y = x*(b-y)+(a-x)*b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul h.size g.diff (abs_nonneg _) ((abs_nonneg _).trans h.size))
      (mul_le_mul h.diff hb (abs_nonneg _) ((abs_nonneg _).trans h.diff))

private theorem Bound.sub {a x m e b y n f : ℚ} (h : Bound a x m e) (g : Bound b y n f)
    (hs : m+n+(e+f) ≤ 1000) :
    Bound (round32 (a-b)) (x-y) (m+n) (err (m+n) (e+f)) := by
  apply rounded _ hs
  constructor
  · exact (abs_sub _ _).trans (add_le_add h.size g.size)
  · rw [show a-b-(x-y) = (a-x)-(b-y) by ring]
    exact (abs_sub _ _).trans (add_le_add h.diff g.diff)

private theorem Bound.neg {a x m e : ℚ} (h : Bound a x m e) : Bound (-a) (-x) m e :=
  ⟨by simpa using h.size, by rw [neg_sub_neg,abs_sub_comm]; exact h.diff⟩

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Products adjacent to a sum.
Independent flags also cover a single rounding of both products together. -/
structure Contraction where
  difference : Bool := false
  normal : Bool := false
  cosine : Bool := false
  index : Bool := false
  tangent : Bool := false

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Default to separate operations. -/
def estimate (i n c : ℚ) (mode : Contraction := {}) :=
  let p := round32 (i*c)
  if c ≤ 1/2 then
    round32 (product mode.difference (round32 (n-i)*round32 (n+i))+product mode.normal (p*p))
  else
    round32 (product mode.index (n*n) -
      product mode.tangent (round32 (i*i)*round32 (1-product mode.cosine (c*c))))

private theorem exactB {x m : ℚ} (h : |x| ≤ m) : Bound x x m 0 := ⟨h,by simp⟩

set_option maxRecDepth 16000 in
theorem estimate_error (i n c : ℚ) (hi : 1 ≤ n ∧ n < i ∧ i ≤ 3)
    (hc : 0 ≤ c ∧ c ≤ 1) (mode : Contraction := {}) :
    |estimate i n c mode - (n^2-i^2*(1-c^2))| ≤ 9/10^6 := by
  obtain ⟨a,b,d⟩ := hi
  have u := exactB (show |i| ≤ 3 by rw [abs_le]; constructor <;> linarith)
  have v := exactB (show |n| ≤ 3 by rw [abs_le]; constructor <;> linarith)
  have w := exactB (show |c| ≤ 1 by rw [abs_of_nonneg hc.1]; exact hc.2)
  unfold estimate
  dsimp only
  split
  · have diff := rounded (exactB (show |n-i| ≤ 2 by rw [abs_le]; constructor <;> linarith)) (by decide +kernel)
    have sum := rounded (exactB (show |n+i| ≤ 6 by rw [abs_le]; constructor <;> linarith)) (by decide +kernel)
    have q := diff.mul sum (by decide +kernel) mode.difference
    have p := u.mul w (by decide +kernel)
    have pp := p.mul p (by decide +kernel) mode.normal
    have h := (q.sub pp.neg (by decide +kernel)).diff
    rw [sub_neg_eq_add,sub_neg_eq_add,
      show (n-i)*(n+i)+i*c*(i*c) = n^2-i^2*(1-c^2) by ring] at h
    exact h.trans (by decide +kernel)
  · have one := exactB (show |(1:ℚ)| ≤ 1 by norm_num)
    have t := (u.mul u (by decide +kernel)).mul (one.sub (w.mul w (by decide +kernel) mode.cosine) (by decide +kernel))
      (by decide +kernel) mode.tangent
    have h := ((v.mul v (by decide +kernel) mode.index).sub t (by decide +kernel)).diff
    rw [sq,sq,sq]
    exact h.trans (by decide +kernel)

theorem bypass_sign (i n c : ℚ) (hi : 1 ≤ n ∧ n < i ∧ i ≤ 3)
    (hc : 0 ≤ c ∧ c ≤ 1)
    (mode : Contraction) (h : round32 (1/10^5) ≤ |estimate i n c mode|) :
    0 < estimate i n c mode * (n^2-i^2*(1-c^2)) := by
  have ht : (9:ℚ)/10^6 < round32 (1/10^5) := by decide +kernel
  have he := abs_le.mp (estimate_error i n c hi hc mode)
  rcases le_abs.mp h with hp | hp
  · exact mul_pos (by linarith) (by linarith [he.2])
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith [he.1])

set_option maxRecDepth 16000 in
theorem tiny_negative (i n c : ℚ) (hi : 1 ≤ n ∧ n < i ∧ i ≤ 3)
    (gap : 1/2^23 ≤ i-n) (hc : 0 ≤ c ∧ c ≤ 1/2^13) (mode : Contraction := {}) :
    estimate i n c mode < 0 ∧ n^2-i^2*(1-c^2) < 0 := by
  have he := estimate_error i n c hi ⟨hc.1,by linarith [hc.2]⟩ mode
  obtain ⟨a,b,d⟩ := hi
  have hp := mul_le_mul d hc.2 hc.1 (by norm_num)
  have hq := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ i) hc.1) hp 2
  have hd := mul_le_mul_of_nonneg_left (show (2:ℚ) ≤ i+n by linarith) (sub_nonneg.mpr b.le)
  have hx : n^2-i^2*(1-c^2) < -(1/10^7) := by nlinarith
  refine ⟨?_,hx.trans (by norm_num)⟩
  by_cases h : i-n ≤ 1/10^5
  · have diff := rounded (exactB (show |n-i| ≤ 1/10^5 by rw [abs_le]; constructor <;> linarith))
      (by decide +kernel)
    have sum := rounded (exactB (show |n+i| ≤ 6 by rw [abs_le]; constructor <;> linarith))
      (by decide +kernel)
    have u := exactB (show |i| ≤ 3 by rw [abs_le]; constructor <;> linarith)
    have w := exactB (show |c| ≤ 1/2^13 by rw [abs_of_nonneg hc.1]; exact hc.2)
    have p := u.mul w (by decide +kernel)
    have q := diff.mul sum (by decide +kernel) mode.difference
    have pp := p.mul p (by decide +kernel) mode.normal
    have r := (q.sub pp.neg (by decide +kernel)).diff
    rw [sub_neg_eq_add,sub_neg_eq_add,
      show (n-i)*(n+i)+i*c*(i*c) = n^2-i^2*(1-c^2) by ring] at r
    have hh := r.trans (show _ ≤ (1:ℚ)/10^7 by decide +kernel)
    unfold estimate
    dsimp only
    rw [ite_eq_left (by linarith [hc.2] : c ≤ 1/2)]
    simp only [show product false = round32 from rfl] at hh
    linarith [(abs_le.mp hh).2]
  · nlinarith [(abs_le.mp he).2]

theorem addition_rounding (x : ℚ) (hx : x = 0 ∨ 1/2^118 ≤ x) (hu : x ≤ 512) :
    (1-1/2^24)*x ≤ round32 x ∧ round32 x ≤ (1+1/2^24)*x ∧ round32 x ≤ 512 := by
  rcases hx with rfl | h
  · rw [round32,roundRat_value_zero]; norm_num
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) h
  have hf := lt_maxMag (show |x| ≤ 1000 by rw [abs_of_pos hp]; linarith)
  rw [abs_of_pos hp] at hf
  have hn : floorMagnitude x / 8388608 ≠ 0 := by
    intro he
    rcases (floorMagnitude_spec x hp.le).2.2 with ht | ht
    · rw [ht] at he; norm_num [maxFinite] at he
    have hh := magnitudeRat_strictMono.monotone (show floorMagnitude x+1 ≤ 8388608 by omega)
    exact (not_lt.mpr h) (ht.trans_le (hh.trans (by decide +kernel)))
  have hr := nearestMagnitude_relative_error x hp.le hf hn
  rw [round32,roundRat_value_positive x hp hf]
  have hu' : magnitudeRat (136*8388608) = 512 := by decide +kernel
  have hh := nearestMagnitude_le_representable x hp.le (136*8388608)
    (by decide) (hu.trans_eq hu'.symm)
  rw [hu'] at hh
  rw [abs_le,show pow2 (-24) = 1/2^24 by decide +kernel] at hr
  exact ⟨by linarith [hr.1],by linarith [hr.2],hh⟩

-- Generalize the mantissa normalization in LightBsdfTurnReduce.
private theorem scaled_magnitude (e : ℤ) (he : -36 ≤ e ∧ e ≤ 9) (m : ℕ) (hm : m < 16777216) :
    ∃ n, n ≤ maxFinite ∧ magnitudeRat n = (m : ℚ) * pow2 e := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ⟨0, Nat.zero_le _, by simp [magnitudeRat_zero]⟩
  set L := Nat.log 2 m with hL
  have h1 : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0.ne'
  have h2 : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hL23 : L ≤ 23 := by
    have : L < 24 := Nat.log_lt_of_lt_pow hm0.ne' (by norm_num; exact hm)
    omega
  set mant := m * 2 ^ (23 - L) with hmant
  have hp : 2 ^ L * 2 ^ (23 - L) = 8388608 := by
    rw [← pow_add, Nat.add_sub_cancel' hL23]; norm_num
  have l : 8388608 ≤ mant := by
    rw [← hp]; exact Nat.mul_le_mul_right _ h1
  have r : mant < 16777216 := by
    have : mant < 2 ^ (L + 1) * 2 ^ (23 - L) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    rw [pow_succ, Nat.mul_right_comm, hp] at this
    omega
  refine ⟨((126+e).toNat + L) * 8388608 + mant, ?_, ?_⟩
  · unfold maxFinite; omega
  · have e1 : (((126+e).toNat + L) * 8388608 + mant) / 8388608 = (126+e).toNat + L + 1 := by omega
    have e2 : (((126+e).toNat + L) * 8388608 + mant) % 8388608 = mant - 8388608 := by omega
    have e3 : 8388608 + (mant - 8388608) = mant := by omega
    unfold magnitudeRat
    simp only [e1, e2]
    rw [ite_eq_right (by omega), e3, hmant]
    unfold pow2
    have e4 : (((126+e).toNat + L + 1 : ℕ) : ℤ) - 150 = e - ((23 - L : ℕ) : ℤ) := by omega
    rw [e4, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    push_cast
    field_simp

private def Small (q : ℚ) : Prop :=
  ∃ m : ℕ, m < 16777216 ∧ ∃ e : ℤ, -36 ≤ e ∧ e ≤ 9 ∧ q = m * pow2 e

private theorem Small.exact (q : ℚ) (h : Small q) : round32 q = q := by
  obtain ⟨m,hm,e,hl,hu,hq⟩ := h
  obtain ⟨k,hk,hv⟩ := scaled_magnitude e ⟨hl,hu⟩ m hm
  rw [hq,← hv,round32]
  rcases (magnitudeRat_nonneg k).eq_or_lt with hz | hp
  · rw [← hz,roundRat_value_zero]
  · have ht := magnitudeRat_strictMono.monotone hk
    have hs : 0 < pow2 103 := by norm_num [pow2]
    rw [roundRat_value_positive _ hp (by linarith),nearestMagnitude_exact _ hk]

/-- Spectral offsets in [0,400] sit on the 2⁻¹⁵ grid. -/
theorem offset_exact (k : ℕ) (hk : k < 16777216) :
    round32 ((k:ℚ)/32768) = (k:ℚ)/32768 := by
  exact Small.exact _ ⟨k,hk,-15,by decide,by decide,by norm_num [pow2]; ring⟩

theorem small_nat_exact (k : ℕ) (hk : k < 16777216) :
    round32 k = k := by
  exact Small.exact _ ⟨k,hk,0,by decide,by decide,by norm_num [pow2]⟩

/-- Every 24-bit draw, including the upper endpoint for a probability
of one, is represented exactly after scaling by 2⁻²⁴. -/
theorem draw_exact (k : ℕ) (hk : k ≤ 16777216) :
    round32 ((k:ℚ)/16777216) = (k:ℚ)/16777216 := by
  apply Small.exact
  rcases hk.eq_or_lt with he|hl
  · subst k
    exact ⟨1,by decide,0,by decide,by decide,by norm_num [pow2]⟩
  exact ⟨k,hl,-24,by decide,by decide,by norm_num [pow2]; ring⟩

private theorem shift (m k : ℕ) (h : 114*8388608 ≤ m)
    (hu : m < (160-k)*8388608) (hk : k ≤ 23) : Small (magnitudeRat m * 2^k) := by
  refine ⟨8388608+m%8388608,by omega,((m/8388608:ℕ):ℤ)-150+k,by omega,by omega,?_⟩
  simp only [magnitudeRat,ite_eq_right (by omega : m/8388608 ≠ 0),pow2]
  rw [mul_assoc,← zpow_natCast (2:ℚ) k,← zpow_add₀ (by norm_num)]

theorem index_shift (m : ℕ) (h : 1 ≤ magnitudeRat m ∧ magnitudeRat m ≤ 3) :
    round32 (magnitudeRat m * 2^23) = magnitudeRat m * 2^23 := by
  apply Small.exact
  apply shift _ _ _ _ (by decide)
  · exact magnitudeRat_strictMono.le_iff_le.mp (le_trans (by decide +kernel) h.1)
  · exact magnitudeRat_strictMono.lt_iff_lt.mp (lt_of_le_of_lt h.2 (by decide +kernel))

private theorem remainder (x : ℚ) (h : Small x) :
    Small (x-⌊x⌋) ∧ Small ((x-⌊x⌋)*512) := by
  obtain ⟨m,hm,e,hl,hu,hx⟩ := h
  have step (z : ℕ) (hz : z < 16777216) (p : ℤ) (hp : -36 ≤ p ∧ p ≤ 0)
      (he : x-⌊x⌋ = z*pow2 p) : Small (x-⌊x⌋) ∧ Small ((x-⌊x⌋)*512) := by
    refine ⟨⟨z,hz,p,hp.1,by omega,he⟩,z,hz,p+9,by omega,by omega,?_⟩
    rw [he,mul_assoc,pow2,pow2,zpow_add₀ (by norm_num)]
    norm_num
  by_cases hp : 0 ≤ e
  · have hh : x = ((m*2^e.toNat:ℕ):ℚ) := by
      rw [hx,pow2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast (2:ℚ),Int.toNat_of_nonneg hp]
    apply step 0 (by decide) 0 (by omega)
    rw [hh,Int.floor_natCast,Int.cast_natCast,sub_self,Nat.cast_zero,zero_mul]
  have he : 0 < pow2 e := by unfold pow2; positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hf := Int.floor_nonneg.mpr hx0
  let z : ℤ := m - ⌊x⌋*2^(-e).toNat
  have hz : x-⌊x⌋ = (z:ℚ)*pow2 e := by
    dsimp [z]
    push_cast
    rw [sub_mul,← hx,mul_assoc,pow2,← zpow_natCast (2:ℚ),
      Int.toNat_of_nonneg (by omega : 0 ≤ -e),← zpow_add₀ (by norm_num)]
    simp
  have hn : 0 ≤ z := by
    have ha := Int.fract_nonneg x
    rw [Int.fract,hz] at ha
    exact_mod_cast nonneg_of_mul_nonneg_left ha he
  have hm' : z ≤ m := sub_le_self _ (by positivity)
  apply step z.toNat (by omega) e (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  exact hz

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Accumulate high-to-low
cosine digits, rounding both float operations at each iteration. -/
def extract : ℕ → ℚ → ℤ
  | 0, _ => 0
  | k+1, c =>
    let x := round32 (c*512)
    ⌊x⌋ * 512^k + extract k (round32 (x-⌊x⌋))

private theorem extract_ok (k : ℕ) (c : ℚ) (hc : 0 ≤ c ∧ c < 1)
    (h : Small (c*512)) : extract k c = ⌊c*512^k⌋ := by
  induction k generalizing c with
  | zero => simpa [extract] using (Int.floor_eq_zero_iff.mpr hc).symm
  | succ k ih =>
    obtain ⟨a,b⟩ := remainder _ h
    rw [extract]
    rw [h.exact,a.exact,ih (c*512-⌊c*512⌋) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ b,
      sub_mul,show (⌊c*512⌋:ℚ)*512^k = ((⌊c*512⌋*512^k:ℤ):ℚ) by push_cast; rfl,
      Int.floor_sub_intCast,pow_succ',← mul_assoc]
    ring

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Each cosine conversion
truncates a nonnegative float strictly below the digit radix. -/
def SafeExtract : ℕ → ℚ → Prop
  | 0, _ => True
  | k+1, c =>
    let x := round32 (c*512)
    0 ≤ x ∧ x < 512 ∧ 0 ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ 511 ∧ SafeExtract k (round32 (x-⌊x⌋))

private theorem extract_range (k : ℕ) (c : ℚ) (hc : 0 ≤ c ∧ c < 1)
    (h : Small (c*512)) : SafeExtract k c := by
  induction k generalizing c with
  | zero => trivial
  | succ k ih =>
    obtain ⟨a,b⟩ := remainder _ h
    rw [SafeExtract,h.exact,a.exact]
    have lo : 0 ≤ c*512 := by linarith [hc.1]
    have up : c*512 < 512 := by linarith [hc.2]
    have hu : ⌊c*512⌋ < 512 := Int.floor_lt.mpr (by norm_num; exact hc.2)
    exact ⟨lo,up,Int.floor_nonneg.mpr lo,by omega,
      ih _ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ b⟩

theorem cosine_digits_safe (m : ℕ) (h : 1/2^13 ≤ magnitudeRat m ∧ magnitudeRat m < 1) :
    SafeExtract 4 (magnitudeRat m) := by
  have hs := shift m 9 (magnitudeRat_strictMono.le_iff_le.mp
    (le_trans (by decide +kernel) h.1))
    (magnitudeRat_strictMono.lt_iff_lt.mp (h.2.trans_le (by decide +kernel))) (by decide)
  exact extract_range _ _ ⟨magnitudeRat_nonneg _,h.2⟩ (by norm_num at hs; exact hs)

theorem cosine_extract (m : ℕ) (h : 1/2^13 ≤ magnitudeRat m ∧ magnitudeRat m < 1) :
    (extract 4 (magnitudeRat m):ℚ) = magnitudeRat m * 2^36 := by
  have hs := shift m 9 (magnitudeRat_strictMono.le_iff_le.mp
    (le_trans (by decide +kernel) h.1))
    (magnitudeRat_strictMono.lt_iff_lt.mp (h.2.trans_le (by decide +kernel))) (by decide)
  obtain ⟨z,hz⟩ := cosine_grid m h.1
  rw [extract_ok _ _ ⟨magnitudeRat_nonneg _,h.2⟩ (by norm_num at hs; exact hs),
    show (512:ℚ)^4 = 2^36 by norm_num,hz,Int.floor_intCast]

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. For descending indices in
[1,3], use the fixed-point path only inside both runtime cutoffs. -/
def corrected (i n c : ℚ) (mode : Contraction := {}) : ℚ :=
  if 1/2^13 ≤ c ∧ c < 1 ∧ |estimate i n c mode| < round32 (1/10^5) then
    let ds := signed ⌊round32 (i*2^23)⌋ ⌊round32 (n*2^23)⌋ (extract 4 c)
    (if high ds < 0 then -1 else 1) * restore round32 (magnitude ds) 0 * 256
  else estimate i n c mode

theorem fallback_error (i n c : ℚ) (a b x : ℤ)
    (ha : i*2^23 = (a:ℚ)) (hb : n*2^23 = (b:ℚ)) (hx : c*2^36 = (x:ℚ))
    (hi : 1 ≤ n ∧ n < i ∧ i ≤ 3) (hc : 0 ≤ c ∧ c < 1) :
    let ds := signed ⌊i*2^23⌋ ⌊n*2^23⌋ ⌊c*2^36⌋
    let q := n^2-i^2*(1-c^2)
    |(if high ds < 0 then (-1:ℚ) else 1) * restore round32 (magnitude ds) 0 * 256 - q|
      ≤ 835/10^9 * |q| := by
  have hi' : 0 ≤ (b:ℚ) ∧ (b:ℚ) ≤ a ∧ (a:ℚ) ≤ 3*2^23 := by
    obtain ⟨h,j,k⟩ := hi
    constructor <;> [linarith; constructor <;> linarith]
  have hc' : 0 ≤ (x:ℚ) ∧ (x:ℚ) < 2^36 := by constructor <;> linarith [hc.1,hc.2]
  have hh := recovered_error a b x (by exact_mod_cast hi') (by exact_mod_cast hc')
    round32 addition_rounding
  have he : (criticalCode a b x:ℚ)/2^118 = n^2-i^2*(1-c^2) := by
    unfold criticalCode
    push_cast
    rw [← ha,← hb,← hx]
    ring
  dsimp only at hh ⊢
  rw [he] at hh
  rw [ha,hb,hx,Int.floor_intCast,Int.floor_intCast,Int.floor_intCast]
  exact hh

private theorem relative_sign (v q : ℚ) (h : |v-q| ≤ 835/10^9 * |q|) :
    0 < v*q ∨ (v = 0 ∧ q = 0) := by
  rcases lt_trichotomy q 0 with hn | rfl | hp
  · rw [abs_of_neg hn,abs_le] at h
    exact Or.inl (mul_pos_of_neg_of_neg (by linarith [h.2]) hn)
  · simp at h
    exact Or.inr ⟨h,rfl⟩
  · rw [abs_of_pos hp,abs_le] at h
    exact Or.inl (mul_pos (by linarith [h.1]) hp)

/-- Descending binary32 indices. The selected result has the exact sign,
including equality, at every clamped binary32 cosine. -/
theorem corrected_sign (mi mn mc : ℕ)
    (hi : 1 ≤ magnitudeRat mn ∧ magnitudeRat mn < magnitudeRat mi ∧ magnitudeRat mi ≤ 3)
    (hc : 0 ≤ magnitudeRat mc ∧ magnitudeRat mc ≤ 1) (mode : Contraction := {}) :
    let i := magnitudeRat mi
    let n := magnitudeRat mn
    let c := magnitudeRat mc
    let q := n^2-i^2*(1-c^2)
    0 < corrected i n c mode * q ∨ (corrected i n c mode = 0 ∧ q = 0) := by
  obtain ⟨a,ha⟩ := index_grid mi (hi.1.trans hi.2.1.le)
  obtain ⟨b,hb⟩ := index_grid mn hi.1
  have hba : b < a := by
    have : (b:ℚ) < a := by linarith [hi.2.1]
    exact_mod_cast this
  have gap : 1/2^23 ≤ magnitudeRat mi - magnitudeRat mn := by
    have : (b:ℚ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith
  dsimp only
  unfold corrected
  split
  next h =>
    obtain ⟨x,hx⟩ := cosine_grid mc h.1
    have he : extract 4 (magnitudeRat mc) = ⌊magnitudeRat mc * 2^36⌋ := by
      rw [← cosine_extract mc ⟨h.1,h.2.1⟩,Int.floor_intCast]
    rw [index_shift mi ⟨hi.1.trans hi.2.1.le,hi.2.2⟩,
        index_shift mn ⟨hi.1,hi.2.1.le.trans hi.2.2⟩,he]
    exact relative_sign _ _ (fallback_error _ _ _ a b x ha hb hx hi ⟨hc.1,h.2.1⟩)
  next h =>
    left
    by_cases ht : magnitudeRat mc < 1/2^13
    · have r := tiny_negative _ _ _ hi gap ⟨hc.1,ht.le⟩ mode
      exact mul_pos_of_neg_of_neg r.1 r.2
    by_cases hu : magnitudeRat mc < 1
    · exact bypass_sign _ _ _ hi hc mode (le_of_not_gt (fun e => h ⟨le_of_not_gt ht,hu,e⟩))
    have he := (abs_le.mp (estimate_error _ _ _ hi hc mode)).1
    rw [le_antisymm hc.2 (le_of_not_gt hu)] at he ⊢
    have hn := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1) hi.1 2
    exact mul_pos (by nlinarith) (by nlinarith)


end MtlxSpec.Extension.LightBsdfFilm.F32.Radix
