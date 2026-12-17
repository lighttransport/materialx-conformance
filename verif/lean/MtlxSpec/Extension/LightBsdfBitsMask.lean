import MtlxSpec.Extension.LightBsdfBitsFresnel
import MtlxSpec.Extension.LightBsdfMaskRel

/-! EXT-SUPPORT: EXT-003 — the bit-level `lb_mask`, underflow included.

`kernel_mask_error`: on the walk's domain the replayed model `KernelBits.mask` is within `16 u` relative of the
exact Smith weight. Inside `lb_root` the squares of the scaled components may underflow; `root_bits` absorbs that,
since the third term is at least `2⁻¹²⁰`. Every other operation stays in the normal range. The domain is
`|α| ≤ 1`, `|v_x|, |v_y|, |l_x|, |l_y| ≤ 2`, `2⁻¹⁴ ≤ v_z ≤ 2` and `LB_CL_MIN ≤ c_l ≤ 2`. -/

namespace MtlxSpec.LightBsdf.BitsMask

open MtlxSpec.Binary32 MtlxSpec.LobeError MtlxSpec.LightBsdf.Underflow MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.LightBsdf.BitsFresnel MtlxSpec.LightBsdf.MaskRel

theorem big100 {q : ℚ} (h : |q| ≤ 64) : |q| ≤ (2 : ℚ) ^ (100 : ℤ) := h.trans (by norm_num)

/-- One rounding with the absolute reserve for underflow. -/
theorem rnd_err {q : ℚ} (h : |q| ≤ 64) : |rnd q - q| ≤ pow2 (-24) * |q| + pow2 (-150) :=
  roundRat_global_error q (finB (big100 h))

/-- A scaled component squared and rounded, against its exact square. -/
theorem square_err {w : ℚ} (h : |w| ≤ 2) :
    |rnd (rnd w * rnd w) - w ^ 2| ≤ 3001 / 1000 * pow2 (-24) * w ^ 2 + 16 * pow2 (-150) ∧
      |rnd w| ≤ 21 / 10 ∧ 0 ≤ rnd (rnd w * rnd w) ∧ rnd (rnd w * rnd w) ≤ 45 / 10 := by
  have u0 : (0 : ℚ) ≤ pow2 (-24) := by norm_num [pow2]
  have e0 : (0 : ℚ) ≤ pow2 (-150) := by rw [pow2_eq]; exact zpow_nonneg two_pos.le _
  have u1 : pow2 (-24) ≤ 1 / 16000000 := by norm_num [pow2]
  have e1 : pow2 (-150) ≤ 1 / 1000000000 := by norm_num [pow2]
  have hX := rnd_err (h.trans (by norm_num))
  set u := pow2 (-24)
  set e := pow2 (-150)
  set X := rnd w
  have hw := abs_nonneg w
  have hX' : |X - w| ≤ u * |w| + e := hX
  have huw : u * |w| ≤ 1 / 8000000 := by
    have := mul_le_mul u1 h hw (by norm_num); linarith
  have hXa : |X| ≤ 21 / 10 := by
    have := abs_sub_abs_le_abs_sub X w; linarith
  have h1 : |X ^ 2 - w ^ 2| ≤ (u * |w| + e) * (2 * |w| + (u * |w| + e)) := by
    rw [show X ^ 2 - w ^ 2 = (X - w) * (2 * w + (X - w)) by ring, abs_mul]
    refine mul_le_mul hX' ?_ (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  have hsq : |w| * |w| = w ^ 2 := by rw [← pow_two, sq_abs]
  have h2 : |X ^ 2 - w ^ 2| ≤ 20001 / 10000 * u * w ^ 2 + 6 * e := by
    refine h1.trans ?_
    have hew : e * |w| ≤ e * 2 := mul_le_mul_of_nonneg_left h e0
    have huu : u * (u * w ^ 2) ≤ 1 / 16000000 * (u * w ^ 2) :=
      mul_le_mul_of_nonneg_right u1 (by positivity)
    have hee : e * e ≤ 1 / 1000000000 * e := mul_le_mul_of_nonneg_right e1 e0
    have hue : e * (u * |w|) ≤ e * (1 / 8000000) := mul_le_mul_of_nonneg_left huw e0
    have e2 : (u * |w| + e) * (2 * |w| + (u * |w| + e)) =
        2 * u * w ^ 2 + u * (u * w ^ 2) + 2 * (e * |w|) + 2 * (e * (u * |w|)) + e * e := by
      rw [← hsq]; ring
    have : 0 ≤ u * w ^ 2 := by positivity
    rw [e2]; linarith
  have hw4 : w ^ 2 ≤ 4 := by
    rw [← hsq]; nlinarith
  have huw2 : u * w ^ 2 ≤ 1 / 4000000 := by
    have := mul_le_mul u1 hw4 (sq_nonneg w) (by norm_num); linarith
  have hX2 : X ^ 2 ≤ 441 / 100 := by
    rw [← sq_abs]; nlinarith [abs_nonneg X]
  have hXX : |X * X| = X ^ 2 := by rw [← pow_two]; exact abs_of_nonneg (sq_nonneg X)
  have h3 := rnd_err (q := X * X) (by rw [hXX]; linarith)
  rw [hXX, ← pow_two] at h3
  have hX2w : X ^ 2 ≤ w ^ 2 + (20001 / 10000 * u * w ^ 2 + 6 * e) := by
    have := (abs_le.1 h2).2; linarith
  have h4 : u * X ^ 2 ≤ u * w ^ 2 + 1 / 10000 * (u * w ^ 2) + e := by
    have a := mul_le_mul_of_nonneg_left hX2w u0
    have b : u * (u * w ^ 2) ≤ 1 / 16000000 * (u * w ^ 2) := mul_le_mul_of_nonneg_right u1 (by positivity)
    have c : u * e ≤ 1 / 16000000 * e := mul_le_mul_of_nonneg_right u1 e0
    have : 0 ≤ u * w ^ 2 := by positivity
    rw [pow_two X] at a ⊢
    nlinarith
  have hfin : |rnd (X * X) - w ^ 2| ≤ 3001 / 1000 * u * w ^ 2 + 16 * e := by
    have tri := abs_sub_le (rnd (X * X)) (X ^ 2) (w ^ 2)
    have : 0 ≤ u * w ^ 2 := by positivity
    rw [pow_two X] at tri h3 h2 h4
    linarith
  refine ⟨hfin, hXa, rnd_nonneg (finB (big100 (by rw [hXX]; linarith))) (mul_self_nonneg X), ?_⟩
  have := (abs_le.1 hfin).2
  linarith

set_option maxHeartbeats 2000000 in
/-- **`lb_root` in binary32:** within `5.01 u` of the exact root, whatever underflows in the first two squares. -/
theorem root_bits {a x y z : B} {α p q r : ℚ} (ha : R a α) (hx : R x p) (hy : R y q) (hz : R z r)
    (hα : |α| ≤ 1) (hp : |p| ≤ 2) (hq : |q| ≤ 2) (hr1 : (2 : ℚ) ^ (-60 : ℤ) ≤ r) (hr2 : r ≤ 2) :
    ∃ t : ℚ, R (KernelBits.root a x y z) t ∧
      LobeError.Rel (Real.sqrt (((α : ℝ) * p) ^ 2 + ((α : ℝ) * q) ^ 2 + (r : ℝ) ^ 2)) (t : ℝ)
        (501 / 100 * (1 / 16777216)) := by
  have hr0 : 0 < r := lt_of_lt_of_le (zpow_pos two_pos _) hr1
  have mulb : ∀ {w : ℚ}, |w| ≤ 2 → |α * w| ≤ 2 := by
    intro w h
    rw [abs_mul]; exact (mul_le_mul hα h (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨ex, bx, x0, x4⟩ := square_err (mulb hp)
  obtain ⟨ey, by', y0, y4⟩ := square_err (mulb hq)
  have RX := R_mul ha hx (big100 ((mulb hp).trans (by norm_num)))
  have RY := R_mul ha hy (big100 ((mulb hq).trans (by norm_num)))
  have sqb : ∀ {X : ℚ}, |X| ≤ 21 / 10 → |X * X| ≤ 64 := by
    intro X h
    rw [abs_mul]; nlinarith [abs_nonneg X]
  have RXX := R_mul RX RX (big100 (sqb bx))
  have RYY := R_mul RY RY (big100 (sqb by'))
  set xx := rnd (rnd (α * p) * rnd (α * p)) with hxx
  set yy := rnd (rnd (α * q) * rnd (α * q)) with hyy
  have s1b : |xx + yy| ≤ 9 := by rw [abs_of_nonneg (by linarith)]; linarith
  have Rs1 := R_add RXX RYY (big100 (s1b.trans (by norm_num)))
  set s1 := rnd (xx + yy) with hs1
  have zzb : |r * r| ≤ 4 := by rw [abs_of_nonneg (mul_self_nonneg r)]; nlinarith
  have Rzz := R_mul hz hz (big100 (zzb.trans (by norm_num)))
  set zz := rnd (r * r) with hzz
  have u0 : (0 : ℚ) ≤ pow2 (-24) := by norm_num [pow2]
  have u1 : pow2 (-24) ≤ 1 / 16000000 := by norm_num [pow2]
  have e0 : (0 : ℚ) ≤ pow2 (-150) := by rw [pow2_eq]; exact zpow_nonneg two_pos.le _
  have zze := rnd_err (zzb.trans (by norm_num))
  rw [← hzz, abs_of_nonneg (mul_self_nonneg r), ← pow_two] at zze
  have s1e := rnd_err (s1b.trans (by norm_num))
  rw [← hs1, abs_of_nonneg (by linarith : 0 ≤ xx + yy)] at s1e
  have s10 : 0 ≤ s1 := rnd_nonneg (finB (big100 (s1b.trans (by norm_num)))) (by linarith)
  have s1u : s1 ≤ 10 := by
    have := (abs_le.1 s1e).2
    have h1 : pow2 (-24) * (xx + yy) ≤ 1 / 16000000 * 9 :=
      mul_le_mul u1 (by linarith) (by linarith) (by norm_num)
    have h2 : pow2 (-150) ≤ 1 / 2 := by norm_num [pow2]
    linarith
  have zz0 : 0 ≤ zz := rnd_nonneg (finB (big100 (zzb.trans (by norm_num)))) (mul_self_nonneg r)
  have zzu : zz ≤ 5 := by
    have := (abs_le.1 zze).2
    have h0 : r ^ 2 ≤ 4 := by nlinarith
    have h1 : pow2 (-24) * r ^ 2 ≤ 1 / 16000000 * 4 := mul_le_mul u1 h0 (sq_nonneg r) (by norm_num)
    have h2 : pow2 (-150) ≤ 1 / 2 := by norm_num [pow2]
    linarith
  have s2b : |s1 + zz| ≤ 15 := by rw [abs_of_nonneg (by linarith)]; linarith
  have Rs := R_add Rs1 Rzz (big100 (s2b.trans (by norm_num)))
  set s := rnd (s1 + zz) with hs
  have se := rnd_err (s2b.trans (by norm_num))
  rw [← hs, abs_of_nonneg (by linarith : 0 ≤ s1 + zz)] at se
  set T : ℚ := (α * p) ^ 2 + (α * q) ^ 2 + r ^ 2 with hT
  -- the third term keeps the underflow reserve negligible
  have hT0 : (2 : ℚ) ^ (-120 : ℤ) ≤ T := by
    have h : (2 : ℚ) ^ (-120 : ℤ) ≤ r ^ 2 := by
      rw [show (2 : ℚ) ^ (-120 : ℤ) = (2 ^ (-60 : ℤ)) ^ 2 by norm_num]
      exact pow_le_pow_left₀ (zpow_nonneg two_pos.le _) hr1 2
    rw [hT]; linarith [sq_nonneg (α * p), sq_nonneg (α * q)]
  have heT : pow2 (-150) ≤ pow2 (-30) * T := by
    have : pow2 (-150) = pow2 (-30) * (2 : ℚ) ^ (-120 : ℤ) := by norm_num [pow2]
    rw [this]; exact mul_le_mul_of_nonneg_left hT0 (by norm_num [pow2])
  have hT' : 0 < T := lt_of_lt_of_le (zpow_pos two_pos _) hT0
  have main : |s - T| ≤ 6 * pow2 (-24) * T := by
    set u := pow2 (-24)
    set e := pow2 (-150)
    have he : e ≤ u * T / 64 := by
      refine heT.trans (le_of_eq ?_)
      have : pow2 (-30) = u / 64 := by norm_num [u, pow2]
      rw [this]; ring
    set W := (α * p) ^ 2 + (α * q) ^ 2 with hW
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    have hTW : T = W + r ^ 2 := rfl
    have d1 : |xx + yy - W| ≤ 3001 / 1000 * u * W + 32 * e := by
      have := abs_add_le (xx - (α * p) ^ 2) (yy - (α * q) ^ 2)
      rw [show xx - (α * p) ^ 2 + (yy - (α * q) ^ 2) = xx + yy - W by rw [hW]; ring] at this
      have h3 : 3001 / 1000 * u * (α * p) ^ 2 + 3001 / 1000 * u * (α * q) ^ 2 = 3001 / 1000 * u * W := by
        rw [hW]; ring
      linarith
    have uT : 0 ≤ u * T := mul_nonneg u0 hT'.le
    have uW : u * W ≤ u * T := mul_le_mul_of_nonneg_left (by rw [hTW]; linarith [sq_nonneg r]) u0
    have uTs : u * T ≤ 1 / 16000000 * T := mul_le_mul_of_nonneg_right u1 hT'.le
    have uuT : u * (u * T) ≤ 1 / 16000000 * (u * T) := mul_le_mul_of_nonneg_right u1 uT
    have b1 : xx + yy ≤ W + 4 * (u * T) := by
      have := (abs_le.1 d1).2; linarith
    have ub1 : u * (xx + yy) ≤ u * W + 4 * (u * (u * T)) := by
      have := mul_le_mul_of_nonneg_left b1 u0; linarith
    have d2 : |s1 - W| ≤ u * W + 3001 / 1000 * u * W + u * T / 1000 + 33 * e := by
      have := abs_sub_le s1 (xx + yy) W
      linarith
    have b2 : s1 + zz ≤ T + 7 * (u * T) := by
      have h1 := (abs_le.1 d2).2
      have h2 := (abs_le.1 zze).2
      have : u * r ^ 2 + u * W = u * T := by rw [hTW]; ring
      have h4 : u * r ^ 2 ≤ u * T := mul_le_mul_of_nonneg_left (by rw [hTW]; linarith) u0
      linarith
    have ub2 : u * (s1 + zz) ≤ u * T + 7 * (u * (u * T)) := by
      have := mul_le_mul_of_nonneg_left b2 u0; linarith
    have tri : |s - T| ≤ |s - (s1 + zz)| + |s1 - W| + |zz - r ^ 2| := by
      have h1 := abs_sub_le s (s1 + zz) T
      have h2 := abs_add_le (s1 - W) (zz - r ^ 2)
      rw [show s1 - W + (zz - r ^ 2) = s1 + zz - T by rw [hTW]; ring] at h2
      linarith
    have h5 : u * r ^ 2 + u * W = u * T := by rw [hTW]; ring
    linarith
  have hsT : 0 < s := by
    have h1 := (abs_le.1 main).1
    have : 6 * pow2 (-24) * T ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right (by norm_num [pow2]) hT'.le
    linarith
  have hs32 : s ≤ 32 := by
    have := (abs_le.1 se).2
    have h1 : pow2 (-24) * (s1 + zz) ≤ 1 / 16000000 * 15 :=
      mul_le_mul u1 (by linarith) (by linarith) (by norm_num)
    have h2 : pow2 (-150) ≤ 1 / 2 := by norm_num [pow2]
    linarith
  have Rr := R_sqrt Rs hsT hs32
  refine ⟨_, Rr, ?_⟩
  have hsF : pow2 (-149) ≤ s := by
    have h1 := (abs_le.1 main).1
    have h2 : 6 * pow2 (-24) * T ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right (by norm_num [pow2]) hT'.le
    have h3 : pow2 (-149) ≤ 1 / 2 * (2 : ℚ) ^ (-120 : ℤ) := by norm_num [pow2]
    refine h3.trans ((mul_le_mul_of_nonneg_left hT0 (by norm_num)).trans ?_)
    linarith only [h1, h2]
  have hsm : s ≤ magnitudeRat maxFinite := hs32.trans (by norm_num [magnitudeRat, maxFinite, pow2])
  have rel := sqrtNearest_relative_error s hsF hsm
  set t := magnitudeRat (sqrtNearest s)
  have eT : ((α : ℝ) * p) ^ 2 + ((α : ℝ) * q) ^ 2 + (r : ℝ) ^ 2 = (T : ℝ) := by rw [hT]; push_cast; ring
  unfold LobeError.Rel
  rw [eT, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT'
  have hsr : (0 : ℝ) ≤ s := by exact_mod_cast hsT.le
  set A := Real.sqrt (T : ℝ) with hA
  set S := Real.sqrt (s : ℝ) with hS
  have A0 : 0 < A := Real.sqrt_pos.2 hTr
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have A2 : A ^ 2 = T := Real.sq_sqrt hTr.le
  have S2 : S ^ 2 = s := Real.sq_sqrt hsr
  have mr : |(s : ℝ) - T| ≤ 6 * (1 / 16777216) * T := by
    have h := Rat.cast_le (K := ℝ) |>.2 main
    have e : (pow2 (-24) : ℚ) = 1 / 16777216 := by norm_num [pow2]
    rw [e] at h; push_cast at h; exact h
  have hSA : |S - A| ≤ 6 * (1 / 16777216) * A := by
    have h1 : |S - A| * A ≤ |(s : ℝ) - T| := by
      rw [show (s : ℝ) - T = (S - A) * (S + A) by rw [← S2, ← A2]; ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ S + A)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : |S - A| * A ≤ (6 * (1 / 16777216) * A) * A := by
      refine h1.trans (mr.trans (le_of_eq ?_))
      rw [← A2]; ring
    exact le_of_mul_le_mul_right h2 A0
  -- the first-order bound `6u` halves under the square root
  have hSA' : |S - A| ≤ 3001 / 1000 * (1 / 16777216) * A := by
    have hlow : (1 - 1 / 1000000) * A ≤ S := by
      have := (abs_le.1 hSA).1; nlinarith
    have h1 : |S - A| * ((2 - 1 / 1000000) * A) ≤ |(s : ℝ) - T| := by
      rw [show (s : ℝ) - T = (S - A) * (S + A) by rw [← S2, ← A2]; ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ S + A)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : |S - A| * ((2 - 1 / 1000000) * A) ≤ (3001 / 1000 * (1 / 16777216) * A) * ((2 - 1 / 1000000) * A) := by
      refine h1.trans (mr.trans ?_)
      rw [← A2]; nlinarith [sq_nonneg A]
    exact le_of_mul_le_mul_right h2 (mul_pos (by norm_num) A0)
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
  rw [e24] at rel
  have tri := abs_sub_le (t : ℝ) S A
  have hS1 : S ≤ (1 + 1 / 1000000) * A := by
    have := (abs_le.1 hSA).2; nlinarith
  nlinarith

/-- `LB_CL_MIN` as the renderer stores it is at least `2⁻⁶⁰`. -/
theorem clMin_ge : ∃ c : ℚ, R (KernelBits.q (1 / 1000000000000000000)) c ∧ (2 : ℚ) ^ (-60 : ℤ) ≤ c := by
  have h0 : (0 : ℚ) ≤ 1 / 1000000000000000000 := by norm_num
  have hb : |(1 / 1000000000000000000 : ℚ)| ≤ 64 := by rw [abs_of_nonneg h0]; norm_num
  refine ⟨_, R_q (big100 hb), ?_⟩
  have := le_rnd (finB (big100 hb)) (a := -60) (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg h0]; norm_num)
  rwa [abs_of_nonneg (rnd_nonneg (finB (big100 hb)) h0)] at this

set_option maxHeartbeats 2000000 in
/-- **The replayed `lb_mask` is within `16 u` of the exact Smith weight**, grazing directions included. -/
theorem kernel_mask_error {a lx ly cl : B} {v : V} {α vx vy vz px py c : ℚ}
    (ha : R a α) (hvx : R v.x vx) (hvy : R v.y vy) (hvz : R v.z vz) (hlx : R lx px) (hly : R ly py) (hcl : R cl c)
    (hα : |α| ≤ 1) (bvx : |vx| ≤ 2) (bvy : |vy| ≤ 2) (vz1 : (2 : ℚ) ^ (-14 : ℤ) ≤ vz) (vz2 : vz ≤ 2)
    (bpx : |px| ≤ 2) (bpy : |py| ≤ 2)
    (c1 : value (KernelBits.q (1 / 1000000000000000000)) ≤ c) (c2 : c ≤ 2) :
    |(value (KernelBits.mask a v lx ly cl) : ℝ) -
        c * (vz + Real.sqrt (((α : ℝ) * vx) ^ 2 + ((α : ℝ) * vy) ^ 2 + (vz : ℝ) ^ 2)) /
          (vz * Real.sqrt (((α : ℝ) * px) ^ 2 + ((α : ℝ) * py) ^ 2 + (c : ℝ) ^ 2) +
            c * Real.sqrt (((α : ℝ) * vx) ^ 2 + ((α : ℝ) * vy) ^ 2 + (vz : ℝ) ^ 2))| ≤
      16 * (1 / 16777216) *
        (c * (vz + Real.sqrt (((α : ℝ) * vx) ^ 2 + ((α : ℝ) * vy) ^ 2 + (vz : ℝ) ^ 2)) /
          (vz * Real.sqrt (((α : ℝ) * px) ^ 2 + ((α : ℝ) * py) ^ 2 + (c : ℝ) ^ 2) +
            c * Real.sqrt (((α : ℝ) * vx) ^ 2 + ((α : ℝ) * vy) ^ 2 + (vz : ℝ) ^ 2))) := by
  obtain ⟨m0, Rm, hm0⟩ := clMin_ge
  rw [Rm.2] at c1
  have hc60 : (2 : ℚ) ^ (-60 : ℤ) ≤ c := hm0.trans c1
  have hc0 : 0 < c := lt_of_lt_of_le (zpow_pos two_pos _) hc60
  have hvz0 : 0 < vz := lt_of_lt_of_le (zpow_pos two_pos _) vz1
  have hvz60 : (2 : ℚ) ^ (-60 : ℤ) ≤ vz := le_trans (by norm_num) vz1
  obtain ⟨rv, Rrv, relv⟩ := root_bits ha hvx hvy hvz hα bvx bvy hvz60 vz2
  obtain ⟨rl, Rrl, rell⟩ := root_bits ha hlx hly hcl hα bpx bpy hc60 c2
  set Rv := Real.sqrt (((α : ℝ) * vx) ^ 2 + ((α : ℝ) * vy) ^ 2 + (vz : ℝ) ^ 2) with hRv
  set Rl := Real.sqrt (((α : ℝ) * px) ^ 2 + ((α : ℝ) * py) ^ 2 + (c : ℝ) ^ 2) with hRl
  -- the roots are at least half the third component and at most 8
  have rootb : ∀ {x y z : ℝ} {t : ℚ}, 0 ≤ z → z ≤ 2 → |x| ≤ 2 → |y| ≤ 2 →
      LobeError.Rel (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) (t : ℝ) (501 / 100 * (1 / 16777216)) →
      z ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ∧ z / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 8 := by
    intro x y z t z0 z2 hx hy h
    have lo : z ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg x, sq_nonneg y])
    have sq2 : ∀ {w : ℝ}, |w| ≤ 2 → w ^ 2 ≤ 4 := by
      intro w hw
      rw [← sq_abs]; nlinarith [abs_nonneg w]
    have hi : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : z ^ 2 ≤ 4 := by nlinarith
      linarith [sq2 hx, sq2 hy]
    unfold LobeError.Rel at h
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have := abs_le.1 h
    refine ⟨lo, ?_, ?_⟩ <;> linarith [this.1, this.2, Real.sqrt_nonneg (x ^ 2 + y ^ 2 + z ^ 2)]
  have ab : ∀ {w : ℚ}, |w| ≤ 2 → |(α : ℝ) * w| ≤ 2 := by
    intro w h
    have h1 : |α * w| ≤ 2 := by
      rw [abs_mul]; exact (mul_le_mul hα h (abs_nonneg _) zero_le_one).trans (by norm_num)
    have := Rat.cast_le (K := ℝ) |>.2 h1
    push_cast at this; exact this
  have vzr : (0 : ℝ) ≤ vz ∧ (vz : ℝ) ≤ 2 := by
    constructor
    · exact_mod_cast hvz0.le
    · exact_mod_cast vz2
  have cr : (0 : ℝ) ≤ c ∧ (c : ℝ) ≤ 2 := by
    constructor
    · exact_mod_cast hc0.le
    · exact_mod_cast c2
  obtain ⟨lov, tv, uv⟩ := rootb vzr.1 vzr.2 (ab bvx) (ab bvy) relv
  obtain ⟨lol, tl, ul⟩ := rootb cr.1 cr.2 (ab bpx) (ab bpy) rell
  have rv1 : (2 : ℚ) ^ (-15 : ℤ) ≤ rv := by
    have h : (vz : ℚ) / 2 ≤ rv := by
      have : ((vz / 2 : ℚ) : ℝ) ≤ (rv : ℝ) := by push_cast; exact tv
      exact_mod_cast this
    have e : (2 : ℚ) ^ (-15 : ℤ) = 2 ^ (-14 : ℤ) / 2 := by norm_num
    rw [e]; exact (div_le_div_of_nonneg_right vz1 two_pos.le).trans h
  have rl1 : (2 : ℚ) ^ (-61 : ℤ) ≤ rl := by
    have h : (c : ℚ) / 2 ≤ rl := by
      have : ((c / 2 : ℚ) : ℝ) ≤ (rl : ℝ) := by push_cast; exact tl
      exact_mod_cast this
    have e : (2 : ℚ) ^ (-61 : ℤ) = 2 ^ (-60 : ℤ) / 2 := by norm_num
    rw [e]; exact (div_le_div_of_nonneg_right hc60 two_pos.le).trans h
  have rv8 : rv ≤ 8 := by exact_mod_cast uv
  have rl8 : rl ≤ 8 := by exact_mod_cast ul
  have rv0 : 0 < rv := lt_of_lt_of_le (zpow_pos two_pos _) rv1
  have rl0 : 0 < rl := lt_of_lt_of_le (zpow_pos two_pos _) rl1
  -- one normal operation on a nonnegative result
  have op : ∀ {w : ℚ} (k : ℤ), -126 ≤ k → k ≤ 40 → (2 : ℚ) ^ k ≤ w → w ≤ 2 ^ (40 : ℤ) →
      Fl (1 / 16777216) (w : ℝ) (rnd w : ℝ) ∧ (2 : ℚ) ^ k ≤ rnd w := by
    intro w k k1 k2 lo hi
    have w0 : 0 ≤ w := (zpow_nonneg two_pos.le _).trans lo
    have wa : |w| ≤ 2 ^ (40 : ℤ) := by rwa [abs_of_nonneg w0]
    have h := step (q := w) (a := k) k1 (by omega) wa (Or.inr (by rwa [abs_of_nonneg w0]))
    refine ⟨h.1, ?_⟩
    have := le_rnd (fin wa) (a := k) k1 (by omega) (by rwa [abs_of_nonneg w0])
    rwa [abs_of_nonneg (rnd_nonneg (fin wa) w0)] at this
  have le8 : ∀ {w : ℚ} (k : ℤ), 0 ≤ w → w ≤ 2 ^ k → k ≤ 100 → -126 ≤ k → rnd w ≤ 2 ^ k := by
    intro w k w0 h k2 k1
    exact (le_abs_self _).trans (rnd_le k1 k2 (by rwa [abs_of_nonneg w0]))
  have p40 : (2 : ℚ) ^ (40 : ℤ) = 1099511627776 := by norm_num
  have mk : ∀ {i j : ℤ} {x y : ℚ}, (2 : ℚ) ^ i ≤ x → (2 : ℚ) ^ j ≤ y → (2 : ℚ) ^ (i + j) ≤ x * y := by
    intro i j x y hx hy
    rw [zpow_add₀ two_ne_zero]
    exact mul_le_mul hx hy (zpow_nonneg two_pos.le _) ((zpow_nonneg two_pos.le _).trans hx)
  -- n1 = vz + rv
  have n1h : vz + rv ≤ 16 := by linarith
  obtain ⟨f1, l1⟩ := op (w := vz + rv) (-14) (by norm_num) (by norm_num) (by linarith) (by rw [p40]; linarith)
  have u1 := le8 (w := vz + rv) 4 (by linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  set n1 := rnd (vz + rv) with hn1
  have n10 : 0 < n1 := lt_of_lt_of_le (zpow_pos two_pos _) l1
  have u1' : n1 ≤ 16 := by norm_num at u1; exact u1
  -- num = cl * n1
  have numl := mk hc60 l1
  have numu : c * n1 ≤ 32 := (mul_le_mul c2 u1' n10.le (by norm_num)).trans (by norm_num)
  obtain ⟨f2, l2⟩ := op (w := c * n1) (-74) (by norm_num) (by norm_num) (by simpa using numl)
    (by rw [p40]; linarith)
  have u2 := le8 (w := c * n1) 5 (mul_nonneg hc0.le n10.le) (by norm_num; linarith) (by norm_num) (by norm_num)
  set num := rnd (c * n1) with hnum
  -- d1 = vz * rl, d2 = cl * rv
  have d1l := mk vz1 rl1
  have d1u : vz * rl ≤ 16 := (mul_le_mul vz2 rl8 rl0.le (by norm_num)).trans (by norm_num)
  obtain ⟨f3, l3⟩ := op (w := vz * rl) (-75) (by norm_num) (by norm_num) (by simpa using d1l)
    (by rw [p40]; linarith)
  have u3 := le8 (w := vz * rl) 4 (mul_nonneg hvz0.le rl0.le) (by norm_num; linarith) (by norm_num)
    (by norm_num)
  have d2l := mk hc60 rv1
  have d2u : c * rv ≤ 16 := (mul_le_mul c2 rv8 rv0.le (by norm_num)).trans (by norm_num)
  obtain ⟨f4, l4⟩ := op (w := c * rv) (-75) (by norm_num) (by norm_num) (by simpa using d2l)
    (by rw [p40]; linarith)
  have u4 := le8 (w := c * rv) 4 (mul_nonneg hc0.le rv0.le) (by norm_num; linarith) (by norm_num) (by norm_num)
  set d1 := rnd (vz * rl) with hd1
  set d2 := rnd (c * rv) with hd2
  have d10 : 0 < d1 := lt_of_lt_of_le (zpow_pos two_pos _) l3
  have d20 : 0 < d2 := lt_of_lt_of_le (zpow_pos two_pos _) l4
  have u3' : d1 ≤ 16 := by norm_num at u3; exact u3
  have u4' : d2 ≤ 16 := by norm_num at u4; exact u4
  obtain ⟨f5, l5⟩ := op (w := d1 + d2) (-75) (by norm_num) (by norm_num) (by linarith) (by rw [p40]; linarith)
  have u5 := le8 (w := d1 + d2) 5 (by linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
  set den := rnd (d1 + d2) with hden
  have den0 : 0 < den := lt_of_lt_of_le (zpow_pos two_pos _) l5
  have u5' : den ≤ 32 := by norm_num at u5; exact u5
  have u2' : num ≤ 32 := by norm_num at u2; exact u2
  have num0 : 0 < num := lt_of_lt_of_le (zpow_pos two_pos _) l2
  have ql : (2 : ℚ) ^ (-79 : ℤ) ≤ num / den := by
    rw [le_div_iff₀ den0]
    refine le_trans ?_ l2
    refine le_trans (mul_le_mul_of_nonneg_left u5' (zpow_nonneg two_pos.le _)) (le_of_eq ?_)
    norm_num
  have qu : num / den ≤ 2 ^ (80 : ℤ) := by
    rw [div_le_iff₀ den0]
    refine u2'.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l5 (zpow_nonneg two_pos.le _))
    norm_num
  have qu40 : num / den ≤ 2 ^ (40 : ℤ) := by
    rw [div_le_iff₀ den0, p40]
    have : (2 : ℚ) ^ (-75 : ℤ) * 1099511627776 ≤ 32 := by norm_num
    have h1 : (32 : ℚ) / 1099511627776 ≤ den ∨ den < 32 / 1099511627776 := le_or_gt _ _
    rcases h1 with h1 | h1
    · linarith
    -- a small denominator has a small numerator: `num ≤ 2^40 den` from `c * n1 ≤ 2^30 * d2`
    have hk : c * n1 ≤ 2 ^ (20 : ℤ) * (c * rv) := by
      have h2 : n1 ≤ 2 ^ (20 : ℤ) * rv := by
        refine u1'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left rv1 (zpow_nonneg two_pos.le _)))
        norm_num
      have := mul_le_mul_of_nonneg_left h2 hc0.le
      linarith
    have hnum2 : num ≤ 2 * (c * n1) := by
      have h := rnd_abs_le (q := c * n1) (by rw [abs_of_nonneg (mul_nonneg hc0.le n10.le), p40]; linarith)
        (by exact_mod_cast f2)
      rw [abs_of_nonneg (mul_nonneg hc0.le n10.le), ← hnum, abs_of_pos num0] at h
      exact h
    have hd2b : c * rv ≤ 2 * d2 := by
      have h := f4.abs_sub
      have w0 : (0 : ℝ) ≤ ((c * rv : ℚ) : ℝ) := by exact_mod_cast mul_nonneg hc0.le rv0.le
      rw [abs_of_nonneg w0] at h
      have := (abs_le.1 h).1
      have : ((c * rv : ℚ) : ℝ) ≤ ((2 * d2 : ℚ) : ℝ) := by push_cast at this w0 ⊢; linarith
      exact Rat.cast_le.1 this
    have hd12 : d1 + d2 ≤ 2 * den := by
      have h := f5.abs_sub
      have w0 : (0 : ℝ) ≤ ((d1 + d2 : ℚ) : ℝ) := by exact_mod_cast (add_pos d10 d20).le
      rw [abs_of_nonneg w0] at h
      have := (abs_le.1 h).1
      have : ((d1 + d2 : ℚ) : ℝ) ≤ ((2 * den : ℚ) : ℝ) := by push_cast at this w0 ⊢; linarith
      exact Rat.cast_le.1 this
    have e20 : (2 : ℚ) ^ (20 : ℤ) = 1048576 := by norm_num
    rw [e20] at hk
    linarith
  obtain ⟨f6, _⟩ := op (w := num / den) (-79) (by norm_num) (by norm_num) ql qu40
  -- the bit model computes these values
  have Rn1 := R_add hvz Rrv (big100 (by rw [abs_of_pos (by linarith : 0 < vz + rv)]; linarith))
  have Rnum := R_mul hcl Rn1 (big100 (by rw [abs_of_pos (mul_pos hc0 n10)]; linarith))
  have Rd1 := R_mul hvz Rrl (big100 (by rw [abs_of_pos (mul_pos hvz0 rl0)]; linarith))
  have Rd2 := R_mul hcl Rrv (big100 (by rw [abs_of_pos (mul_pos hc0 rv0)]; linarith))
  have Rden := R_add Rd1 Rd2 (big100 (by rw [abs_of_pos (add_pos d10 d20)]; linarith))
  have Rq := R_div Rnum Rden den0.ne' (by
    rw [abs_of_pos (div_pos num0 den0)]
    exact qu40.trans (by norm_num))
  have hmask : KernelBits.mask a v lx ly cl =
      div' (mul' cl (add' v.z (KernelBits.root a v.x v.y v.z)))
        (add' (mul' v.z (KernelBits.root a lx ly cl)) (mul' cl (KernelBits.root a v.x v.y v.z))) := by
    unfold KernelBits.mask
    simp only []
    rw [if_neg]
    rw [hcl.2, Rm.2]
    exact not_lt.2 c1
  rw [hmask, Rq.2]
  have F1 : Fl (1 / 16777216) ((vz : ℝ) + rv) (n1 : ℝ) := by exact_mod_cast f1
  have F2 : Fl (1 / 16777216) ((c : ℝ) * n1) (num : ℝ) := by exact_mod_cast f2
  have F3 : Fl (1 / 16777216) ((vz : ℝ) * rl) (d1 : ℝ) := by exact_mod_cast f3
  have F4 : Fl (1 / 16777216) ((c : ℝ) * rv) (d2 : ℝ) := by exact_mod_cast f4
  have F5 : Fl (1 / 16777216) ((d1 : ℝ) + d2) (den : ℝ) := by exact_mod_cast f5
  have F6 : Fl (1 / 16777216) ((num : ℝ) / den) (rnd (num / den) : ℝ) := by
    have := f6
    push_cast at this; exact this
  have vzp : (0 : ℝ) < vz := by exact_mod_cast hvz0
  have cp : (0 : ℝ) < c := by exact_mod_cast hc0
  exact lb_mask_rel (by norm_num) le_rfl vzp cp (vzp.trans_le lov) (cp.trans_le lol) relv rell
    F1 F2 F3 F4 F5 F6

end MtlxSpec.LightBsdf.BitsMask
