import MtlxSpec.Extension.LightBsdfRoundedInputs
import MtlxSpec.AnisotropicPowerExpr
import MtlxSpec.Binary32Sqrt

/-! EXT-SUPPORT: EXT-003 — the reflection sample weight with directed binary32 rounding.

`F · G2/G1` at given direction words, rounded so that the result never exceeds the exact value
at those words. Glass reflection and refraction samples carry the same `G2/G1`. Errors in
producing the sampled directions are not covered. -/
namespace MtlxSpec.LightBsdf
open Binary32 Real MtlxSpec.Certified
set_option maxRecDepth 20000

private theorem around_some (q : ℚ) (hq : |q| ≤ 1000) :
    ∃ e, around (roundRat q).bits = some e := by
  have ha : (if q<0 then -q else q) = |q| := by
    split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (le_of_not_gt h)).symm
  have big : (1000:ℚ) < magnitudeRat maxFinite + pow2 103 := by
    rw [maxFinite_value]; norm_num [pow2]
  have ho : ¬magnitudeRat maxFinite + pow2 103 ≤ |q| := by linarith
  have hm : magnitudeRat 1233125376 = 1048576 := by norm_num [magnitudeRat, pow2]
  have h := nearestMagnitude_le_representable |q| (abs_nonneg _) 1233125376
    (by norm_num [maxFinite]) (by rw [hm]; linarith)
  have n : nearestMagnitude |q| ≤ 1233125376 := magnitudeRat_strictMono.le_iff_le.mp h
  have mag : magnitude (roundRat q).bits = nearestMagnitude |q| := by
    simp only [roundRat, ha, if_neg ho]
    exact magnitude_pack _ _ (by omega)
  refine ⟨_, if_pos (?_ : magnitude (roundRat q).bits < maxFinite)⟩
  rw [mag]; exact lt_of_le_of_lt n (by norm_num [maxFinite])

/-- The next binary32 value at or above `q`. -/
def up32 (q : ℚ) : ℚ :=
  let bits := (roundRat q).bits
  if q ≤ value bits then value bits
  else match around bits with
    | some e => value e.upper
    | none => value bits

/-- The next binary32 value at or below `q`, floored at zero. -/
def down32 (q : ℚ) : ℚ :=
  let bits := (roundRat q).bits
  max 0 (if value bits ≤ q then value bits
  else match around bits with
    | some e => value e.lower
    | none => 0)

theorem le_up32 (q : ℚ) (hq : |q| ≤ 1000) : q ≤ up32 q := by
  obtain ⟨e, he⟩ := around_some q hq
  unfold up32
  dsimp only
  split
  · assumption
  · rw [he]
    exact_mod_cast (around_roundRat_sound q false e he).2.2

theorem down32_nonneg (q : ℚ) : 0 ≤ down32 q := le_max_left _ _

theorem down32_le (q : ℚ) (h0 : 0 ≤ q) : down32 q ≤ q := by
  unfold down32
  dsimp only
  refine max_le h0 ?_
  split
  · assumption
  · split
    · rename_i e he
      exact_mod_cast (around_roundRat_sound q false e he).2.1
    · exact h0

/-- Square root moved one relative step up, from the correctly rounded root. -/
def rootUp32 (s : ℚ) : ℚ :=
  up32 (value (Binary32.sqrt (roundRat s).bits).bits * (1 + 2 * u32q))

def rootDown32 (s : ℚ) : ℚ :=
  down32 (value (Binary32.sqrt (roundRat s).bits).bits * (1 - 2 * u32q))

/-- A positive binary32 value and its rounded root. -/
private theorem root_close (s : ℚ) (hs : 0 < s) (h100 : s ≤ 100) (hw : round32 s = s) :
    0 ≤ value (Binary32.sqrt (roundRat s).bits).bits ∧
      value (Binary32.sqrt (roundRat s).bits).bits ≤ 100 ∧
    |(value (Binary32.sqrt (roundRat s).bits).bits : ℝ) - √(s:ℝ)| ≤ (u32q:ℝ) * √(s:ℝ) := by
  set b := (roundRat s).bits with hb
  have vb : value b = s := hw
  have hf : exponent b < 255 :=
    roundRat_finite_below_overflow s (lt_maxMag (by rw [abs_of_pos hs]; linarith))
  have sg : sign b = false := by
    cases h : sign b
    · rfl
    · have : value b = -magnitudeRat (magnitude b) := by
        simp [value, toRat, show exponent b ≠ 255 by omega, h]
      linarith [magnitudeRat_nonneg (magnitude b)]
  have zr : isZero b = false := by
    cases h : isZero b
    · rfl
    · have hm : magnitude b = 0 := by simpa [isZero] using h
      have : value b = 0 := by
        simp [value, toRat, show exponent b ≠ 255 by omega, hm, magnitudeRat_zero]
      linarith
  have rel := sqrt_positive_relative_error b hf sg zr
  have two : (2:ℝ)^(-24:Int) = (u32q:ℝ) := by
    have : u32q = 1/16777216 := by unfold u32q pow2; norm_num
    rw [this]; norm_num
  rw [two, vb] at rel
  have n0 : 0 ≤ value (Binary32.sqrt b).bits := by
    rw [sqrt_positive_value b hf sg zr]; exact magnitudeRat_nonneg _
  refine ⟨n0, ?_, rel⟩
  have s10 : √(s:ℝ) ≤ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (s:ℝ) ≤ 100 := by exact_mod_cast h100
    linarith
  have u1 : (u32q:ℝ) ≤ 1 := by
    have : u32q ≤ 1 := le_trans u32q_le (by norm_num)
    exact_mod_cast this
  have u0 : (0:ℝ) ≤ u32q := by exact_mod_cast u32q_nonneg
  have : (value (Binary32.sqrt b).bits : ℝ) ≤ 100 := by
    have := (abs_le.mp rel).2
    nlinarith [Real.sqrt_nonneg (s:ℝ)]
  exact_mod_cast this

theorem sqrt_le_rootUp32 (s : ℚ) (hs : 0 < s) (h100 : s ≤ 100) (hw : round32 s = s) :
    √(s:ℝ) ≤ rootUp32 s := by
  obtain ⟨r0, r1, rel⟩ := root_close s hs h100 hw
  set r := value (Binary32.sqrt (roundRat s).bits).bits with hr
  have uq : u32q = 1/16777216 := by unfold u32q pow2; norm_num
  have h := le_up32 (r * (1 + 2 * u32q)) (by
    rw [abs_of_nonneg (mul_nonneg r0 (by rw [uq]; norm_num)), uq]; nlinarith)
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  refine le_trans ?_ (show (r:ℝ) * (1 + 2 * u32q) ≤ rootUp32 s by rw [rootUp32, ← hr]; exact h')
  have u : (u32q:ℝ) = 1/16777216 := by rw [uq]; norm_num
  have := (abs_le.mp rel).1
  rw [u] at this ⊢
  nlinarith [Real.sqrt_nonneg (s:ℝ)]

theorem rootDown32_le_sqrt (s : ℚ) (hs : 0 < s) (h100 : s ≤ 100) (hw : round32 s = s) :
    (rootDown32 s : ℝ) ≤ √(s:ℝ) := by
  obtain ⟨r0, _, rel⟩ := root_close s hs h100 hw
  set r := value (Binary32.sqrt (roundRat s).bits).bits with hr
  have uq : u32q = 1/16777216 := by unfold u32q pow2; norm_num
  have h := down32_le (r * (1 - 2 * u32q)) (mul_nonneg r0 (by rw [uq]; norm_num))
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  refine le_trans (show (rootDown32 s : ℝ) ≤ (r:ℝ) * (1 - 2 * u32q) by
    rw [rootDown32, ← hr]; exact h') ?_
  have u : (u32q:ℝ) = 1/16777216 := by rw [uq]; norm_num
  have := (abs_le.mp rel).2
  rw [u] at this ⊢
  nlinarith [Real.sqrt_nonneg (s:ℝ)]

/-! ### Capped upward operations, so every intermediate stays bounded -/

/-- Upward rounding with a representable cap. -/
def upCap (c q : ℚ) : ℚ := min c (up32 q)

private theorem le_upCap {c q : ℚ} (h : q ≤ c) (h0 : 0 ≤ q) (h1 : q ≤ 1000) : q ≤ upCap c q :=
  le_min h (le_up32 q (by rwa [abs_of_nonneg h0]))

private theorem round32_value_nonneg (b : Bits) (hf : exponent b < 255) (h : 0 ≤ value b) :
    round32 (value b) = value b := by
  rcases h.eq_or_lt with z | p
  · rw [← z, round32, roundRat_value_zero]
  have sg : sign b = false := by
    cases hs : sign b
    · rfl
    · have : value b = -magnitudeRat (magnitude b) := by
        simp [value, toRat, show exponent b ≠ 255 by omega, hs]
      linarith [magnitudeRat_nonneg (magnitude b)]
  have v := value_nonnegative_of_sign_false b hf sg
  have m := finite_magnitude_le b hf
  have big : magnitudeRat (magnitude b) < magnitudeRat maxFinite + pow2 103 :=
    lt_of_le_of_lt (magnitudeRat_strictMono.monotone m)
      (lt_add_of_pos_right _ (by unfold pow2; positivity))
  rw [v] at p ⊢
  rw [round32, roundRat_value_positive _ p big, nearestMagnitude_exact _ m]

/-- `v` is a nonnegative finite binary32 value. -/
private def Good (q : ℚ) : Prop := 0 ≤ q ∧ round32 q = q

private theorem good_up (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1000) : Good (up32 q) := by
  have n : 0 ≤ up32 q := h0.trans (le_up32 q (by rwa [abs_of_nonneg h0]))
  obtain ⟨e, he⟩ := around_some q (by rwa [abs_of_nonneg h0])
  have c := around_roundRat_sound q false e he
  have f : exponent (roundRat q).bits < 255 :=
    roundRat_finite_below_overflow q (lt_maxMag (by rwa [abs_of_nonneg h0]))
  refine ⟨n, ?_⟩
  revert n
  unfold up32
  dsimp only
  split
  · exact round32_value_nonneg _ f
  · rw [he]; exact round32_value_nonneg _ c.1.2

private theorem good_upCap64 (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 64) : Good (upCap 64 q) := by
  unfold upCap
  rcases min_choice (64:ℚ) (up32 q) with h | h <;> rw [h]
  · exact ⟨by norm_num, by decide +kernel⟩
  · exact good_up q h0 (by linarith)

private theorem good_down (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1000) : Good (down32 q) := by
  obtain ⟨e, he⟩ := around_some q (by rwa [abs_of_nonneg h0])
  have c := around_roundRat_sound q false e he
  have f : exponent (roundRat q).bits < 255 :=
    roundRat_finite_below_overflow q (lt_maxMag (by rwa [abs_of_nonneg h0]))
  refine ⟨down32_nonneg q, ?_⟩
  have z : round32 0 = 0 := by rw [round32, roundRat_value_zero]
  have pick : ∀ b : Bits, exponent b < 255 → round32 (max 0 (value b)) = max 0 (value b) := by
    intro b hb
    rcases le_total (value b) 0 with h | h
    · rw [max_eq_left h, z]
    · rw [max_eq_right h, round32_value_nonneg b hb h]
  unfold down32
  dsimp only
  split
  · exact pick _ f
  · rw [he]; exact pick _ c.1.1

/-! ### Smith root in both directions -/

/-- `(α|x|)² + (α|y|)² + z²`, every operation rounded up. -/
def rootSqUp (α x y z : ℚ) : ℚ :=
  let a := upCap 4 (α * |x|)
  let b := upCap 4 (α * |y|)
  upCap 64 (upCap 32 (upCap 16 (a * a) + upCap 16 (b * b)) + upCap 16 (z * z))

def rootSqDown (α x y z : ℚ) : ℚ :=
  let a := down32 (α * |x|)
  let b := down32 (α * |y|)
  down32 (down32 (down32 (a * a) + down32 (b * b)) + down32 (z * z))

def smithUp (α x y z : ℚ) : ℚ := min 16 (rootUp32 (rootSqUp α x y z))

def smithDown (α x y z : ℚ) : ℚ :=
  if rootSqDown α x y z = 0 then 0 else rootDown32 (rootSqDown α x y z)

/-- Accepted words for one direction. -/
structure SmithInput (α x y z : ℚ) : Prop where
  a0 : 0 ≤ α
  a1 : α ≤ 1
  x2 : |x| ≤ 2
  y2 : |y| ≤ 2
  z0 : 0 < z
  z2 : z ≤ 2

private theorem sq_bounds {α x y z : ℚ} (h : SmithInput α x y z) :
    (rootSqDown α x y z : ℝ) ≤ (α*x)^2 + (α*y)^2 + z^2 ∧
    ((α:ℝ)*x)^2 + (α*y)^2 + z^2 ≤ rootSqUp α x y z ∧ 0 < rootSqUp α x y z ∧
    rootSqUp α x y z ≤ 64 ∧ Good (rootSqUp α x y z) ∧ Good (rootSqDown α x y z) := by
  have part : ∀ t : ℚ, |t| ≤ 2 → 0 ≤ α * |t| ∧ α * |t| ≤ 2 := by
    intro t ht
    refine ⟨mul_nonneg h.a0 (abs_nonneg _), ?_⟩
    exact (mul_le_mul h.a1 ht (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have sqe : ∀ t : ℚ, (α * |t|) * (α * |t|) = (α*t)^2 := by
    intro t; rw [show (α*t)^2 = α^2 * t^2 by ring, ← sq_abs t]; ring
  have zz0 : 0 ≤ z * z := mul_self_nonneg z
  have zz4 : z * z ≤ 4 := by nlinarith [h.z0, h.z2]
  -- upward
  have up : ∀ t : ℚ, |t| ≤ 2 → let a := upCap 4 (α * |t|)
      (α*t)^2 ≤ upCap 16 (a * a) ∧ upCap 16 (a * a) ≤ 16 ∧ 0 ≤ upCap 16 (a * a) := by
    intro t ht a
    have p := part t ht
    have al : α * |t| ≤ a := le_upCap (by linarith [p.2]) p.1 (by linarith [p.2])
    have a0 : 0 ≤ a := p.1.trans al
    have a4 : a ≤ 4 := min_le_left _ _
    have s : a * a ≤ 16 := by nlinarith
    have l := le_upCap s (mul_nonneg a0 a0) (by linarith)
    refine ⟨?_, min_le_left _ _, (mul_nonneg a0 a0).trans l⟩
    rw [← sqe]; exact (mul_le_mul al al p.1 a0).trans l
  obtain ⟨ux, ux1, ux0⟩ := up x h.x2
  obtain ⟨uy, uy1, uy0⟩ := up y h.y2
  set A := upCap 16 (upCap 4 (α * |x|) * upCap 4 (α * |x|))
  set B := upCap 16 (upCap 4 (α * |y|) * upCap 4 (α * |y|))
  have zc := le_upCap (c := 16) (q := z * z) (by linarith) zz0 (by linarith)
  have zc1 : upCap 16 (z * z) ≤ 16 := min_le_left _ _
  have ab := le_upCap (c := 32) (q := A + B) (by linarith) (add_nonneg ux0 uy0) (by linarith)
  have ab1 : upCap 32 (A + B) ≤ 32 := min_le_left _ _
  have tot0 : 0 ≤ upCap 32 (A + B) + upCap 16 (z * z) := by
    have := (add_nonneg ux0 uy0).trans ab
    linarith [zz0.trans zc]
  have tot1 : upCap 32 (A + B) + upCap 16 (z * z) ≤ 64 := by linarith
  have tot := le_upCap (c := 64) tot1 tot0 (by linarith)
  have gu := good_upCap64 _ tot0 tot1
  have bigU : (α*x)^2 + (α*y)^2 + z^2 ≤ rootSqUp α x y z := by
    refine le_trans ?_ tot
    nlinarith
  have posU : 0 < rootSqUp α x y z := by
    have : 0 < z^2 := pow_pos h.z0 2
    linarith [sq_nonneg (α*x), sq_nonneg (α*y)]
  -- downward
  have dn : ∀ t : ℚ, |t| ≤ 2 → let a := down32 (α * |t|)
      down32 (a * a) ≤ (α*t)^2 ∧ down32 (a * a) ≤ 4 ∧ 0 ≤ down32 (a * a) := by
    intro t ht a
    have p := part t ht
    have al : a ≤ α * |t| := down32_le _ p.1
    have a0 : 0 ≤ a := down32_nonneg _
    have l := down32_le (a * a) (mul_nonneg a0 a0)
    have s : a * a ≤ (α*t)^2 := by rw [← sqe]; exact mul_le_mul al al a0 p.1
    have s4 : a * a ≤ 4 := by nlinarith [p.2]
    exact ⟨l.trans s, l.trans s4, down32_nonneg _⟩
  obtain ⟨dx, dx4, dx0⟩ := dn x h.x2
  obtain ⟨dy, dy4, dy0⟩ := dn y h.y2
  set C := down32 (down32 (α * |x|) * down32 (α * |x|))
  set D := down32 (down32 (α * |y|) * down32 (α * |y|))
  have cd := down32_le (C + D) (add_nonneg dx0 dy0)
  have zd := down32_le (z * z) zz0
  have t0 : 0 ≤ down32 (C + D) + down32 (z * z) := add_nonneg (down32_nonneg _) (down32_nonneg _)
  have td := down32_le _ t0
  have gd := good_down _ t0 (by linarith)
  have bigD : rootSqDown α x y z ≤ (α*x)^2 + (α*y)^2 + z^2 := by
    refine td.trans ?_
    nlinarith
  exact ⟨by exact_mod_cast bigD, by exact_mod_cast bigU, posU, min_le_left _ _, gu, gd⟩

theorem smith_bounds {α x y z : ℚ} (h : SmithInput α x y z) :
    (smithDown α x y z : ℝ) ≤ anisotropicRoot α α x y z ∧
    anisotropicRoot α α x y z ≤ smithUp α x y z ∧ 0 ≤ smithDown α x y z ∧
    smithUp α x y z ≤ 16 := by
  obtain ⟨dn, up, pos, le64, gu, gd⟩ := sq_bounds h
  have S8 : ((α:ℝ)*x)^2 + (α*y)^2 + z^2 ≤ 64 := by
    refine up.trans ?_; exact_mod_cast le64
  have U := sqrt_le_rootUp32 _ pos (by linarith) gu.2
  have rootU : anisotropicRoot α α x y z ≤ √(rootSqUp α x y z : ℝ) := Real.sqrt_le_sqrt up
  have r8 : anisotropicRoot α α x y z ≤ 8 := by
    unfold anisotropicRoot
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  refine ⟨?_, ?_, ?_, min_le_left _ _⟩
  · unfold smithDown
    split
    · rw [Rat.cast_zero]; exact Real.sqrt_nonneg _
    · rename_i ne
      have p : 0 < rootSqDown α x y z := lt_of_le_of_ne gd.1 (Ne.symm ne)
      have d100 : rootSqDown α x y z ≤ 100 := by
        have : (rootSqDown α x y z : ℝ) ≤ 100 := by linarith
        exact_mod_cast this
      exact (rootDown32_le_sqrt _ p d100 gd.2).trans (Real.sqrt_le_sqrt dn)
  · -- the cap at 16 cannot cut below the true root, which is at most 8
    unfold smithUp
    push_cast [Rat.cast_min]
    exact le_min (by linarith) (rootU.trans U)
  · unfold smithDown
    split
    · exact le_rfl
    · exact down32_nonneg _

/-! ### The weight -/

/-- `G2/G1`: numerator rounded down, denominator rounded up. -/
def maskDown32 (α vx vy vz lx ly lz : ℚ) : ℚ :=
  inwardUnit32 (down32 (lz * down32 (vz + smithDown α vx vy vz)) /
    upCap 128 (upCap 64 (vz * smithUp α lx ly lz) + upCap 64 (lz * smithUp α vx vy vz)))

/-- Schlick Fresnel, every operation rounded down. -/
def schlickDown32 (f0 c : ℚ) : ℚ :=
  let o := down32 (1 - c)
  let o2 := down32 (o * o)
  let o5 := down32 (down32 (o2 * o2) * o)
  inwardUnit32 (f0 + down32 (down32 (1 - f0) * o5))

def weightDown32 (α f0 c vx vy vz lx ly lz : ℚ) : ℚ :=
  inwardUnit32 (schlickDown32 f0 c * maskDown32 α vx vy vz lx ly lz)

theorem maskDown32_below {α vx vy vz lx ly lz : ℚ} (v : SmithInput α vx vy vz)
    (l : SmithInput α lx ly lz) :
    Below (maskDown32 α vx vy vz lx ly lz)
      (anisotropicMask α α vx vy vz lx ly lz) := by
  obtain ⟨vd, vu, vd0, vu16⟩ := smith_bounds v
  obtain ⟨_, lu, _, lu16⟩ := smith_bounds l
  have vz0 : (0:ℝ) < vz := by exact_mod_cast v.z0
  have lz0 : (0:ℝ) < lz := by exact_mod_cast l.z0
  have rv := vz0.trans_le (anisotropicRoot_ge α α vx vy vz vz0.le)
  have rl := lz0.trans_le (anisotropicRoot_ge α α lx ly lz lz0.le)
  have mask : anisotropicMask α α vx vy vz lx ly lz =
      lz * (vz + anisotropicRoot α α vx vy vz) /
        (vz * anisotropicRoot α α lx ly lz + lz * anisotropicRoot α α vx vy vz) := by
    unfold anisotropicMask; rw [if_neg (not_le.mpr lz0)]
  have su0 : ∀ a b c : ℚ, SmithInput α a b c → 0 ≤ smithUp α a b c := by
    intro a b c h
    have := (Real.sqrt_nonneg _).trans (smith_bounds h).2.1
    exact_mod_cast this
  have lu0 := su0 _ _ _ l
  have vu0 := su0 _ _ _ v
  -- denominator from above
  set p := vz * smithUp α lx ly lz with hp
  set q := lz * smithUp α vx vy vz with hq
  have p0 : 0 ≤ p := mul_nonneg v.z0.le lu0
  have q0 : 0 ≤ q := mul_nonneg l.z0.le vu0
  have p32 : p ≤ 32 := by nlinarith [v.z2, v.z0]
  have q32 : q ≤ 32 := by nlinarith [l.z2, l.z0]
  have pc := le_upCap (c := 64) (by linarith) p0 (by linarith)
  have qc := le_upCap (c := 64) (by linarith) q0 (by linarith)
  have pc1 : upCap 64 p ≤ 64 := min_le_left _ _
  have qc1 : upCap 64 q ≤ 64 := min_le_left _ _
  have den := le_upCap (c := 128) (q := upCap 64 p + upCap 64 q) (by linarith)
    (add_nonneg (p0.trans pc) (q0.trans qc)) (by linarith)
  set D := upCap 128 (upCap 64 p + upCap 64 q) with hD
  have Dex : (vz:ℝ) * anisotropicRoot α α lx ly lz + lz * anisotropicRoot α α vx vy vz ≤ D := by
    have a : (vz:ℝ) * anisotropicRoot α α lx ly lz ≤ p := by
      rw [hp]; push_cast; exact mul_le_mul_of_nonneg_left lu vz0.le
    have b : (lz:ℝ) * anisotropicRoot α α vx vy vz ≤ q := by
      rw [hq]; push_cast; exact mul_le_mul_of_nonneg_left vu lz0.le
    have c : ((p + q : ℚ) : ℝ) ≤ D := by
      exact_mod_cast (add_le_add pc qc).trans den
    push_cast at c
    linarith
  -- numerator from below
  have s0 : 0 ≤ vz + smithDown α vx vy vz := add_nonneg v.z0.le vd0
  have sl := down32_le _ s0
  have m0 : 0 ≤ lz * down32 (vz + smithDown α vx vy vz) := mul_nonneg l.z0.le (down32_nonneg _)
  set N := down32 (lz * down32 (vz + smithDown α vx vy vz)) with hN
  have Nq : N ≤ lz * (vz + smithDown α vx vy vz) :=
    (down32_le _ m0).trans (mul_le_mul_of_nonneg_left sl l.z0.le)
  have Nex : (N:ℝ) ≤ lz * (vz + anisotropicRoot α α vx vy vz) := by
    have := (Rat.cast_le (K := ℝ)).mpr Nq
    push_cast at this
    exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_right vd _) lz0.le)
  have N0 : (0:ℝ) ≤ N := by exact_mod_cast (hN ▸ down32_nonneg _ : 0 ≤ N)
  have den0 : (0:ℝ) < vz * anisotropicRoot α α lx ly lz + lz * anisotropicRoot α α vx vy vz :=
    add_pos (mul_pos vz0 rl) (mul_pos lz0 rv)
  rw [mask]
  refine Below.round ?_ (div_nonneg (mul_nonneg lz0.le (add_pos vz0 rv).le) den0.le)
  push_cast
  exact div_le_div₀ (mul_nonneg lz0.le (add_pos vz0 rv).le) Nex den0 Dex

theorem schlickDown32_below (f0 c : ℚ) (f00 : 0 ≤ f0) (f01 : f0 ≤ 1) (c1 : c ≤ 1) :
    Below (schlickDown32 f0 c) (f0 + (1 - f0) * (1 - c)^5) := by
  have o0 : 0 ≤ 1 - c := by linarith
  have h0 : 0 ≤ 1 - f0 := by linarith
  have step : ∀ {a b a' b' : ℚ}, 0 ≤ a → a ≤ a' → 0 ≤ b → b ≤ b' →
      down32 (a * b) ≤ a' * b' := by
    intro a b a' b' x y z w
    exact (down32_le _ (mul_nonneg x z)).trans (mul_le_mul y w z (x.trans y))
  have o := down32_le _ o0
  have o2 := step (down32_nonneg _) o (down32_nonneg _) o
  have o4 := step (down32_nonneg _) o2 (down32_nonneg _) o2
  have o5 := step (down32_nonneg _) o4 (down32_nonneg _) o
  have t := step (down32_nonneg _) (down32_le _ h0) (down32_nonneg _) o5
  have e : (1 - f0) * ((1 - c) * (1 - c) * ((1 - c) * (1 - c)) * (1 - c)) =
      (1 - f0) * (1 - c)^5 := by ring
  rw [e] at t
  have ex : (0:ℚ) ≤ f0 + (1 - f0) * (1 - c)^5 :=
    add_nonneg f00 (mul_nonneg h0 (pow_nonneg o0 5))
  refine Below.round ?_ (by exact_mod_cast ex)
  have r := add_le_add_right t f0
  exact_mod_cast r

/-- The computed weight never exceeds `F · G2/G1` at the same direction words. -/
theorem weightDown32_below {α f0 c vx vy vz lx ly lz : ℚ} (v : SmithInput α vx vy vz)
    (l : SmithInput α lx ly lz) (f00 : 0 ≤ f0) (f01 : f0 ≤ 1) (c1 : c ≤ 1) :
    Below (weightDown32 α f0 c vx vy vz lx ly lz)
      ((f0 + (1 - f0) * (1 - c)^5) * anisotropicMask α α vx vy vz lx ly lz) :=
  (schlickDown32_below f0 c f00 f01 c1).mul (maskDown32_below v l)

end MtlxSpec.LightBsdf
