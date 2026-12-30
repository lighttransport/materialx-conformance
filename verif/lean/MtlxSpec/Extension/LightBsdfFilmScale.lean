import MtlxSpec.Extension.LightBsdfFilmInt32

/-! EXT-SUPPORT: EXT-004 — binary32 scaling in the critical reconstruction. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Radix
open MtlxSpec.Binary32 MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem up (m k : ℕ) (hm : 8388608 ≤ m) :
    magnitudeRat (m + k*8388608) = magnitudeRat m * 2^k := by
  have he : (m+k*8388608)/8388608 = m/8388608+k := by omega
  have hf : (m+k*8388608)%8388608 = m%8388608 := by omega
  simp only [magnitudeRat,he,hf,ite_eq_right (by omega : m/8388608+k ≠ 0),
    ite_eq_right (by omega : m/8388608 ≠ 0),pow2]
  rw [show ((m/8388608+k:ℕ):ℤ)-150 = ((m/8388608:ℕ):ℤ)-150+k by omega,
      zpow_add₀ (by norm_num),zpow_natCast,mul_assoc]

private theorem exact_pair (m : ℕ) (hm : m ≤ maxFinite) :
    round32 (magnitudeRat m) = magnitudeRat m ∧
    round32 (-magnitudeRat m) = -magnitudeRat m := by
  have hf := magnitudeRat_strictMono.monotone hm
  have ht : 0 < pow2 103 := by norm_num [pow2]
  unfold round32
  rcases (magnitudeRat_nonneg m).eq_or_lt with hz | hp
  · simp [← hz,roundRat_value_zero]
  constructor
  · rw [roundRat_value_positive _ hp (by linarith),nearestMagnitude_exact _ hm]
  · rw [roundRat_value_negative _ (by linarith) (by linarith),neg_neg,nearestMagnitude_exact _ hm]

/-- After j digits a nonzero accumulator has biased exponent at least
127 − 9j. At j = 14 this is exactly the first normal binade. -/
def Acc (j : ℕ) (v : ℚ) : Prop :=
  v = 0 ∨ ∃ m : ℕ, (127-9*j)*8388608 ≤ m ∧ m ≤ 127*8388608 ∧ v = magnitudeRat m

private theorem lower_round (x : ℚ) (m : ℕ) (hm : m ≤ maxFinite)
    (h : magnitudeRat m ≤ x) : m ≤ nearestMagnitude x := by
  have he := nearestMagnitude_nearest x ((magnitudeRat_nonneg _).trans h) m hm
  by_contra! hn
  have hl := magnitudeRat_strictMono hn
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)] at he
  linarith

private theorem down (a b : ℕ) (h : (127-9*b)*8388608 ≤ a) :
      (127-9*(b+1))*8388608 ≤ a - 9*8388608 := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.sub_sub, Nat.sub_mul]
  exact Nat.sub_le_sub_right h _

private theorem scale_step (j : ℕ) (hj : j < 14) (v : ℚ) (hv : Acc j v)
    (d : ℤ) (hd : 0 ≤ d ∧ d ≤ 511) :
    Acc (j+1) (round32 (v+d)/512) ∧
    round32 (round32 (v+d)/512) = round32 (v+d)/512 := by
  have h1 : magnitudeRat (127*8388608) = 1 := by decide +kernel
  have h2 : magnitudeRat (136*8388608) = 512 := by decide +kernel
  have hlo : (127-9*j)*8388608 ≤ 127*8388608 := by omega
  have hlim := (magnitudeRat_strictMono.monotone hlo).trans_eq h1
  have hd0 : (0:ℚ) ≤ d := by exact_mod_cast hd.1
  have hd1 : (d:ℚ) ≤ 511 := by exact_mod_cast hd.2
  have hr : v+d = 0 ∨
      (magnitudeRat ((127-9*j)*8388608) ≤ v+d ∧ v+d ≤ 512) := by
    rcases hv with rfl | ⟨m,hl,hu,rfl⟩
    · by_cases h : d = 0
      · simp [h]
      have : (1:ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      right; constructor <;> linarith
    · right
      constructor <;> linarith [magnitudeRat_strictMono.monotone hl,
        magnitudeRat_strictMono.monotone hu]
  rcases hr with hz | ⟨hl,hu⟩
  · simp [hz,round32,roundRat_value_zero,Acc]
  have hp : 0 < v+d := lt_of_lt_of_le
    (by rw [← magnitudeRat_zero]; exact magnitudeRat_strictMono (by omega)) hl
  have hf := lt_maxMag (show |v+d| ≤ 1000 by rw [abs_of_pos hp]; linarith)
  rw [abs_of_pos hp] at hf
  have ha := lower_round _ _ (by unfold maxFinite; omega) hl
  have hb := magnitudeRat_strictMono.le_iff_le.mp
    (nearestMagnitude_le_representable _ hp.le _ (by decide) (hu.trans_eq h2.symm))
  let m := nearestMagnitude (v+d) - 9*8388608
  have hm : 8388608 ≤ m := by unfold m; omega
  have hu' : m ≤ 127*8388608 := by unfold m; omega
  have hx : round32 (v+d)/512 = magnitudeRat m := by
    rw [round32,roundRat_value_positive _ hp hf,div_eq_iff (by norm_num : (512:ℚ) ≠ 0)]
    have hs := up m 9 hm
    rw [show m+9*8388608 = nearestMagnitude (v+d) by unfold m; omega] at hs
    norm_num at hs
    exact hs
  rw [hx]
  exact ⟨Or.inr ⟨m,down _ _ ha,hu',rfl⟩,
    (exact_pair m (by unfold maxFinite; omega)).1⟩

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Round every addition and
power-of-two division, including the last one. -/
def restore32 : List ℤ → ℚ → ℚ
  | [], v => v
  | d :: ds, v => restore32 ds (round32 (round32 (v+d)/512))

theorem restore32_ok (ds : List ℤ) (hd : Within ds 0 511)
    (j : ℕ) (hj : j+ds.length ≤ 14) (v : ℚ) (hv : Acc j v) :
    restore32 ds v = restore round32 ds v ∧ Acc (j+ds.length) (restore32 ds v) := by
  induction ds generalizing j v with
  | nil => simpa [restore32,restore] using hv
  | cons d ds ih =>
    rw [Within,List.forall_mem_cons] at hd
    rw [List.length_cons] at hj
    obtain ⟨ha,he⟩ := scale_step j (by omega) v hv d hd.1
    rw [restore32,restore,he,List.length_cons,show j+(ds.length+1) = j+1+ds.length by omega]
    exact ih hd.2 (j+1) (by omega) _ ha

theorem normal_floor (v : ℚ) (h : Acc 14 v) :
    v = 0 ∨ 1/2^126 ≤ v ∧ v ≤ 1 := by
  rcases h with rfl | ⟨m,a,b,rfl⟩
  · exact Or.inl rfl
  exact Or.inr ⟨le_trans (by decide +kernel) (magnitudeRat_strictMono.monotone a),
    (magnitudeRat_strictMono.monotone b).trans (by decide +kernel)⟩

private theorem finish (s v : ℚ) (hs : s = -1 ∨ s = 1) (hv : Acc 14 v) :
    round32 (round32 (s*v)*256) = s*v*256 := by
  rcases hv with rfl | ⟨m,hl,hu,rfl⟩
  · simp [round32,roundRat_value_zero]
  have h := exact_pair m (by unfold maxFinite; omega)
  have g := exact_pair (m+8*8388608) (by unfold maxFinite; omega)
  rw [up m 8 (by omega),show (2:ℚ)^8 = 256 by norm_num] at g
  rcases hs with rfl | rfl
  · rw [neg_one_mul,h.2,neg_mul,g.2]
  · rw [one_mul,h.1,g.1]

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Signed output after all
binary32 operations on the fourteen magnitude digits. -/
def output32 (ds : List ℤ) : ℚ :=
  let s : ℚ := if high ds < 0 then -1 else 1
  round32 (round32 (s*restore32 (magnitude ds) 0)*256)

private theorem emit_len (xs : List ℤ) (s c : ℤ) : (emit s xs c).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [emit,List.length_cons,ih,List.length_cons]

private theorem signed_len (i n c : ℤ) : (signed i n c).length = 14 := by
  have nl (xs : List ℤ) (b : ℤ) : (norm b xs 0).length = xs.length := by
    by_cases h : xs = []
    · simp [h,norm]
    exact (norm_ok _ _ _ h).2
  simp only [signed,nl,(plus_ok _ _).2,(conv_ok _ _).2,List.length_append,
    List.length_replicate,List.length_map,digits,emit_len]
  decide

theorem output32_ok (ds : List ℤ) (len : ds.length = 14) :
    output32 ds = (if high ds < 0 then -1 else 1) * restore round32 (magnitude ds) 0 * 256 := by
  have he : (magnitude ds).length = 14 := by unfold magnitude; rw [emit_len,len]
  obtain ⟨h,ha⟩ := restore32_ok (magnitude ds) (emit_range _ _ _) 0
    (by omega) 0 (Or.inl rfl)
  rw [he,Nat.zero_add] at ha
  unfold output32
  dsimp only
  rw [finish _ _ (by split <;> simp) ha,h]

/- The smallest positive digit vector reaches the normal boundary.
This is a digit-loop witness, independent of optical reachability. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem minimum_normal :
    restore32 (1 :: List.replicate 13 0) 0 = 1/2^126 := by
  decide +kernel

theorem output32_error (i n c : ℤ) (hi : 0 ≤ n ∧ n ≤ i ∧ i ≤ 3*2^23)
    (hc : 0 ≤ c ∧ c < 2^36) :
    |output32 (signed i n c) - (criticalCode i n c:ℚ)/2^118|
      ≤ 835/10^9 * |(criticalCode i n c:ℚ)/2^118| := by
  rw [output32_ok _ (signed_ok i n c hi hc).2]
  exact recovered_error i n c hi hc round32 addition_rounding

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Model binary32 rounding
at every reconstruction step for descending prepared indices in [1,3]. -/
def corrected32 (i n c : ℚ) (mode : Contraction := {}) : ℚ :=
  if 1/2^13 ≤ c ∧ c < 1 ∧ |estimate i n c mode| < round32 (1/10^5) then
    output32 (signed ⌊round32 (i*2^23)⌋ ⌊round32 (n*2^23)⌋ (extract 4 c))
  else estimate i n c mode

theorem corrected32_eq (i n c : ℚ) (mode : Contraction) :
    corrected32 i n c mode = corrected i n c mode := by
  unfold corrected32 corrected
  split
  · exact output32_ok _ (signed_len _ _ _)
  · rfl

theorem corrected32_sign (mi mn mc : ℕ)
    (hi : 1 ≤ magnitudeRat mn ∧ magnitudeRat mn < magnitudeRat mi ∧ magnitudeRat mi ≤ 3)
    (hc : 0 ≤ magnitudeRat mc ∧ magnitudeRat mc ≤ 1) (mode : Contraction := {}) :
    let i := magnitudeRat mi
    let n := magnitudeRat mn
    let c := magnitudeRat mc
    let q := n^2-i^2*(1-c^2)
    0 < corrected32 i n c mode * q ∨ (corrected32 i n c mode = 0 ∧ q = 0) := by
  dsimp only
  rw [corrected32_eq]
  exact corrected_sign mi mn mc hi hc mode

end MtlxSpec.Extension.LightBsdfFilm.F32.Radix
