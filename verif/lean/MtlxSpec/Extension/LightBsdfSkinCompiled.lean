import MtlxSpec.Extension.LightBsdfSkinResponse
import MtlxSpec.Extension.LightBsdfBinary32Bound

/-!
EXT-SUPPORT: EXT-004 — rounding error of the compiled skin profile, anchoring, strip pass and
coat pass in binary32.

The evaluators below transcribe LightRT `skin.h` (`lbs_skin_basis`, the anchoring product of
`lbs_skin_profile`) and `lightbsdf_spectral.h` (`lbs_strip_pass`, `lbs_coat_skin_through`,
`lbs_skin_f0`) operation by operation with the deterministic nearest-even `round32`: every
literal and every operation rounds once, in source order, without contraction (an ISO-mode or
`-ffp-contract=off` build). They are computable, so single inputs can be replayed against the C
code; the theorems bound each against the exact rational model of `LightBsdfSkinResponse`.

The proofs chain `round32_add_error`, `round32_sub_error`, `round32_mul_error` and
`round32_div_error` through numeric absolute bounds (`st_*`) and magnitude bounds (`mag_*`).
No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSkinCompiled

open MtlxSpec.LightBsdf MtlxSpec.Binary32 MtlxSpec.LightBsdfSkinResponse

set_option maxHeartbeats 4000000

/-! ### Step lemmas: one rounded operation with numeric bounds -/

theorem abs_le_of_err {x x' ex X : ℚ} (hx : |x' - x| ≤ ex) (hX : |x| ≤ X) : |x'| ≤ X + ex := by
  have h := abs_sub_abs_le_abs_sub x' x
  linarith

theorem st_const (q : ℚ) {E : ℚ} (hq : |q| ≤ 1000) (hE : u32q * |q| + eta32q ≤ E) :
    |round32 q - q| ≤ E :=
  (round32_error q (lt_maxMag hq)).trans hE

theorem st_round {q Q E : ℚ} (hq : |q| ≤ Q) (hQ : Q ≤ 1000) (hE : u32q * Q + eta32q ≤ E) :
    |round32 q - q| ≤ E :=
  (round32_error q (lt_maxMag (hq.trans hQ))).trans
    (le_trans (by have := mul_le_mul_of_nonneg_left hq u32q_nonneg; linarith) hE)

theorem st_add {x x' y y' ex ey X Y E : ℚ} (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hX : |x| ≤ X) (hY : |y| ≤ Y) (hb : X + ex + (Y + ey) ≤ 1000)
    (hE : u32q * (X + ex + (Y + ey)) + eta32q + (ex + ey) ≤ E) :
    |round32 (x' + y') - (x + y)| ≤ E := by
  have h1 := abs_le_of_err hx hX
  have h2 := abs_le_of_err hy hY
  have hfin : |x' + y'| ≤ 1000 := (abs_add_le _ _).trans (by linarith)
  have h := round32_add_error x x' y y' ex ey hx hy (lt_maxMag hfin)
  have hu := mul_le_mul_of_nonneg_left (add_le_add h1 h2) u32q_nonneg
  linarith

theorem st_sub {x x' y y' ex ey X Y E : ℚ} (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hX : |x| ≤ X) (hY : |y| ≤ Y) (hb : X + ex + (Y + ey) ≤ 1000)
    (hE : u32q * (X + ex + (Y + ey)) + eta32q + (ex + ey) ≤ E) :
    |round32 (x' - y') - (x - y)| ≤ E := by
  have h1 := abs_le_of_err hx hX
  have h2 := abs_le_of_err hy hY
  have hfin : |x' - y'| ≤ 1000 := (abs_sub _ _).trans (by linarith)
  have h := round32_sub_error x x' y y' ex ey hx hy (lt_maxMag hfin)
  have hu := mul_le_mul_of_nonneg_left (add_le_add h1 h2) u32q_nonneg
  linarith

theorem st_mul {x x' y y' ex ey X Y E : ℚ} (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hX : |x| ≤ X) (hY : |y| ≤ Y) (hb : (X + ex) * (Y + ey) ≤ 1000)
    (hE : u32q * ((X + ex) * (Y + ey)) + eta32q + ((Y + ey) * ex + (X + ex + ex) * ey) ≤ E) :
    |round32 (x' * y') - x * y| ≤ E := by
  have h1 := abs_le_of_err hx hX
  have h2 := abs_le_of_err hy hY
  have hfin : |x' * y'| ≤ 1000 := by
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans hb
  exact (round32_mul_error x x' y y' ex ey (X + ex) (Y + ey) hx hy h1 h2
    (lt_maxMag hfin)).trans hE

theorem st_div {x x' y y' ex ey X my E : ℚ} (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (hX : |x| ≤ X) (hlo : my ≤ |y|) (_hmy : ey < my) (hm0 : 0 < my - ey)
    (hb : (X + ex) / (my - ey) ≤ 1000)
    (hE : u32q * ((X + ex) / (my - ey)) + eta32q +
      (ex / (my - ey) + (X + ex + ex) * ey / ((my - ey) * (my - ey))) ≤ E) :
    |round32 (x' / y') - x / y| ≤ E := by
  have h1 := abs_le_of_err hx hX
  have hy' : my - ey ≤ |y'| := by
    have h := abs_sub_abs_le_abs_sub y y'
    rw [abs_sub_comm] at h
    linarith
  have hfin : |x' / y'| ≤ 1000 := by
    rw [abs_div]
    calc |x'| / |y'| ≤ (X + ex) / (my - ey) :=
          div_le_div₀ ((abs_nonneg _).trans h1) h1 hm0 hy'
      _ ≤ 1000 := hb
  have hey : 0 ≤ ey := (abs_nonneg _).trans hy
  exact (round32_div_error x x' y y' ex ey (X + ex) (my - ey) hx hy h1 hy' (by linarith) hm0
    (lt_maxMag hfin)).trans hE

theorem mag_add {x y X Y Z : ℚ} (hX : |x| ≤ X) (hY : |y| ≤ Y) (hZ : X + Y ≤ Z) :
    |x + y| ≤ Z := (abs_add_le _ _).trans (by linarith)

theorem mag_sub {x y X Y Z : ℚ} (hX : |x| ≤ X) (hY : |y| ≤ Y) (hZ : X + Y ≤ Z) :
    |x - y| ≤ Z := (abs_sub _ _).trans (by linarith)

theorem mag_mul {x y X Y Z : ℚ} (hX : |x| ≤ X) (hY : |y| ≤ Y) (hZ : X * Y ≤ Z) :
    |x * y| ≤ Z := by
  rw [abs_mul]
  exact (mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)).trans hZ

theorem mag_div {x y X my Z : ℚ} (hX : |x| ≤ X) (hlo : my ≤ |y|) (hmy : 0 < my)
    (hZ : X / my ≤ Z) : |x / y| ≤ Z := by
  rw [abs_div]
  exact (div_le_div₀ ((abs_nonneg _).trans hX) hX hmy hlo).trans hZ

/-! ### Profile basis and normal anchoring (`skin.h`) -/

/-- SPEC: EXT-004 skin, skin.h lbs_skin_basis and lbs_skin_profile: the binary32 normalizer
`5.0f/6.0f + b/10.0f + c*(17.0f/330.0f) + g/66.0f`, left to right. -/
def den32 (b c g : ℚ) : ℚ :=
  round32 (round32 (round32 (round32 (5/6) + round32 (b / 10)) + round32 (c * round32 (17/330))) +
    round32 (g / 66))

/-- SPEC: EXT-004 skin, skin.h lbs_skin_basis numerator for `μ ∈ [0, 1]` (the clamp is the
identity): `x = 1 - μ`, `x2 = x x`, `x4 = x2 x2`, `x10 = (x4 x4) x2`, then
`(1 - x2) + b (x2 - x4) + c (x4 - x10) + g x10`. -/
def num32 (b c g μ : ℚ) : ℚ :=
  let x := round32 (1 - μ)
  let x2 := round32 (x * x)
  let x4 := round32 (x2 * x2)
  let x10 := round32 (round32 (x4 * x4) * x2)
  round32 (round32 (round32 (round32 (1 - x2) + round32 (b * round32 (x2 - x4))) +
    round32 (c * round32 (x4 - x10))) + round32 (g * x10))

/-- SPEC: EXT-004 skin, skin.h lbs_skin_basis. -/
def basis32 (b c g μ : ℚ) : ℚ := round32 (num32 b c g μ / den32 b c g)

/-- SPEC: EXT-004 skin, skin.h lbs_skin_profile return value:
`basis(mi) * basis(mo) * (n * LBS_SKIN_NORMAL_GAIN)` with `LBS_SKIN_NORMAL_GAIN = 1.083004f`. -/
def anchored32 (b c g mi mo : ℚ) : ℚ :=
  round32 (round32 (basis32 b c g mi * basis32 b c g mo) *
    round32 (den32 b c g * round32 (1083004/1000000)))

/-- SPEC: EXT-004 skin, the exact basis numerator in the evaluation order of `lbs_skin_basis`. -/
def numC (b c g x : ℚ) : ℚ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x10 := x4 * x4 * x2
  (1 - x2) + b * (x2 - x4) + c * (x4 - x10) + g * x10

theorem profile_eq (b c g μ : ℚ) :
    profile b c g μ = numC b c g (1 - μ) / normalizer b c g := by
  unfold profile numC; ring

/-- The numerator is a convex combination of `1, b, c, g`, so it lies in `[0, 7/2]`. -/
theorem numC_mem {b c g x : ℚ} (hb0 : 0 ≤ b) (hb1 : b ≤ 7/2) (hc0 : 0 ≤ c) (hc1 : c ≤ 7/2)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 7/2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ numC b c g x ∧ numC b c g x ≤ 7/2 := by
  unfold numC
  have h2 : x * x ≤ 1 := by nlinarith
  have h20 : 0 ≤ x * x := by positivity
  have h4 : x * x * (x * x) ≤ x * x := by nlinarith
  have h40 : 0 ≤ x * x * (x * x) := by positivity
  have h8 : x * x * (x * x) * (x * x * (x * x)) ≤ x * x * (x * x) := by nlinarith
  have h80 : 0 ≤ x * x * (x * x) * (x * x * (x * x)) := by positivity
  have h10 : x * x * (x * x) * (x * x * (x * x)) * (x * x) ≤ x * x * (x * x) := by nlinarith
  have h100 : 0 ≤ x * x * (x * x) * (x * x * (x * x)) * (x * x) := by positivity
  constructor
  · nlinarith [mul_nonneg hb0 (sub_nonneg.2 h4), mul_nonneg hc0 (sub_nonneg.2 h10),
      mul_nonneg hg0 h100]
  · nlinarith [mul_le_mul_of_nonneg_right hb1 (sub_nonneg.2 h4),
      mul_le_mul_of_nonneg_right hc1 (sub_nonneg.2 h10), mul_le_mul_of_nonneg_right hg1 h100]

theorem normalizer_ge {b c g : ℚ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hg0 : 0 ≤ g) :
    5/6 ≤ normalizer b c g := by
  unfold normalizer; nlinarith [div_nonneg hb0 (by norm_num : (0:ℚ) ≤ 10),
    div_nonneg hg0 (by norm_num : (0:ℚ) ≤ 66)]

theorem den32_error (b c g : ℚ) (mb : |b| ≤ 7/2) (mc : |c| ≤ 7/2) (mg : |g| ≤ 7/2) :
    |den32 b c g - normalizer b c g| ≤ (22799/68719476736 : ℚ) := by
  unfold den32 normalizer
  have dr0 : |b - b| ≤ 0 := by simp
  have dr1 : |c - c| ≤ 0 := by simp
  have dr2 : |g - g| ≤ 0 := by simp
  have dr3 : |(10 : ℚ) - (10 : ℚ)| ≤ 0 := by simp
  have dm3 : |(10 : ℚ)| ≤ (10 : ℚ) := by norm_num
  have dlo3 : (10 : ℚ) ≤ |(10 : ℚ)| := by norm_num
  have dr4 : |(66 : ℚ) - (66 : ℚ)| ≤ 0 := by simp
  have dm4 : |(66 : ℚ)| ≤ (66 : ℚ) := by norm_num
  have dlo4 : (66 : ℚ) ≤ |(66 : ℚ)| := by norm_num
  obtain ⟨df5, hdf5⟩ : ∃ v : ℚ, v = round32 (5/6 : ℚ) := ⟨_, rfl⟩
  have dr5 : |df5 - (5/6 : ℚ)| ≤ (1707/34359738368 : ℚ) := by rw [hdf5]; exact st_const (5/6 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have dm5 : |(5/6 : ℚ)| ≤ (5/6 : ℚ) := by norm_num
  obtain ⟨df6, hdf6⟩ : ∃ v : ℚ, v = round32 (b / (10 : ℚ)) := ⟨_, rfl⟩
  obtain ⟨de6, hde6⟩ : ∃ v : ℚ, v = b / (10 : ℚ) := ⟨_, rfl⟩
  have dm6 : |de6| ≤ (7/20 : ℚ) := by rw [hde6]; exact mag_div mb dlo3 (by norm_num) (by norm_num)
  have dr6 : |df6 - de6| ≤ (717/34359738368 : ℚ) := by rw [hdf6, hde6]; exact st_div dr0 dr3 mb dlo3 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨df7, hdf7⟩ : ∃ v : ℚ, v = round32 (df5 + df6) := ⟨_, rfl⟩
  obtain ⟨de7, hde7⟩ : ∃ v : ℚ, v = (5/6 : ℚ) + de6 := ⟨_, rfl⟩
  have dm7 : |de7| ≤ (148/125 : ℚ) := by rw [hde7]; exact mag_add dm5 dm6 (by norm_num)
  have dr7 : |df7 - de7| ≤ (9695/68719476736 : ℚ) := by rw [hdf7, hde7]; exact st_add dr5 dr6 dm5 dm6 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨df8, hdf8⟩ : ∃ v : ℚ, v = round32 (17/330 : ℚ) := ⟨_, rfl⟩
  have dr8 : |df8 - (17/330 : ℚ)| ≤ (53/17179869184 : ℚ) := by rw [hdf8]; exact st_const (17/330 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have dm8 : |(17/330 : ℚ)| ≤ (17/330 : ℚ) := by norm_num
  obtain ⟨df9, hdf9⟩ : ∃ v : ℚ, v = round32 (c * df8) := ⟨_, rfl⟩
  obtain ⟨de9, hde9⟩ : ∃ v : ℚ, v = c * (17/330 : ℚ) := ⟨_, rfl⟩
  have dm9 : |de9| ≤ (181/1000 : ℚ) := by rw [hde9]; exact mag_mul mc dm8 (by norm_num)
  have dr9 : |df9 - de9| ≤ (1481/68719476736 : ℚ) := by rw [hdf9, hde9]; exact st_mul dr1 dr8 mc dm8 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨df10, hdf10⟩ : ∃ v : ℚ, v = round32 (df7 + df9) := ⟨_, rfl⟩
  obtain ⟨de10, hde10⟩ : ∃ v : ℚ, v = de7 + de9 := ⟨_, rfl⟩
  have dm10 : |de10| ≤ (273/200 : ℚ) := by rw [hde10]; exact mag_add dm7 dm9 (by norm_num)
  have dr10 : |df10 - de10| ≤ (131/536870912 : ℚ) := by rw [hdf10, hde10]; exact st_add dr7 dr9 dm7 dm9 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨df11, hdf11⟩ : ∃ v : ℚ, v = round32 (g / (66 : ℚ)) := ⟨_, rfl⟩
  obtain ⟨de11, hde11⟩ : ∃ v : ℚ, v = g / (66 : ℚ) := ⟨_, rfl⟩
  have dm11 : |de11| ≤ (27/500 : ℚ) := by rw [hde11]; exact mag_div mg dlo4 (by norm_num) (by norm_num)
  have dr11 : |df11 - de11| ≤ (109/34359738368 : ℚ) := by rw [hdf11, hde11]; exact st_div dr2 dr4 mg dlo4 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨df12, hdf12⟩ : ∃ v : ℚ, v = round32 (df10 + df11) := ⟨_, rfl⟩
  obtain ⟨de12, hde12⟩ : ∃ v : ℚ, v = de10 + de11 := ⟨_, rfl⟩
  have dm12 : |de12| ≤ (1419/1000 : ℚ) := by rw [hde12]; exact mag_add dm10 dm11 (by norm_num)
  have dr12 : |df12 - de12| ≤ (22799/68719476736 : ℚ) := by rw [hdf12, hde12]; exact st_add dr10 dr11 dm10 dm11 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact dr12
theorem normalizer_le {b c g : ℚ} (mb : |b| ≤ 7/2) (mc : |c| ≤ 7/2) (mg : |g| ≤ 7/2) :
    |normalizer b c g| ≤ (1419/1000 : ℚ) := by
  unfold normalizer
  refine mag_add (mag_add (mag_add (X := 5/6) (by norm_num) (mag_div mb
    (by norm_num : (10:ℚ) ≤ |(10:ℚ)|) (by norm_num) le_rfl) le_rfl)
    (mag_mul mc (by norm_num : |(17/330 : ℚ)| ≤ 17/330) le_rfl) le_rfl)
    (mag_div mg (by norm_num : (66:ℚ) ≤ |(66:ℚ)|) (by norm_num) le_rfl) (by norm_num)

theorem num32_error (b c g μ : ℚ) (mb : |b| ≤ 7/2) (mc : |c| ≤ 7/2) (mg : |g| ≤ 7/2)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |num32 b c g μ - numC b c g (1 - μ)| ≤ (70029/4294967296 : ℚ) := by
  unfold num32 numC
  dsimp only
  have nr0 : |b - b| ≤ 0 := by simp
  have nr1 : |c - c| ≤ 0 := by simp
  have nr2 : |g - g| ≤ 0 := by simp
  have nr3 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have nm3 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  have nr4 : |μ - μ| ≤ 0 := by simp
  obtain ⟨nf5, hnf5⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - μ) := ⟨_, rfl⟩
  obtain ⟨ne5, hne5⟩ : ∃ v : ℚ, v = (1 : ℚ) - μ := ⟨_, rfl⟩
  have nm5 : |ne5| ≤ (1 : ℚ) := by rw [hne5]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have nr5 : |nf5 - ne5| ≤ (4097/68719476736 : ℚ) := by rw [hnf5, hne5]; exact st_round (Q := (1 : ℚ)) (by rw [← hne5]; exact nm5) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf6, hnf6⟩ : ∃ v : ℚ, v = round32 (nf5 * nf5) := ⟨_, rfl⟩
  obtain ⟨ne6, hne6⟩ : ∃ v : ℚ, v = ne5 * ne5 := ⟨_, rfl⟩
  have nm6 : |ne6| ≤ (1 : ℚ) := by rw [hne6]; exact mag_mul nm5 nm5 (by norm_num)
  have nr6 : |nf6 - ne6| ≤ (12291/68719476736 : ℚ) := by rw [hnf6, hne6]; exact st_mul nr5 nr5 nm5 nm5 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf7, hnf7⟩ : ∃ v : ℚ, v = round32 (nf6 * nf6) := ⟨_, rfl⟩
  obtain ⟨ne7, hne7⟩ : ∃ v : ℚ, v = ne6 * ne6 := ⟨_, rfl⟩
  have nm7 : |ne7| ≤ (1 : ℚ) := by rw [hne7]; exact mag_mul nm6 nm6 (by norm_num)
  have nr7 : |nf7 - ne7| ≤ (28679/68719476736 : ℚ) := by rw [hnf7, hne7]; exact st_mul nr6 nr6 nm6 nm6 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf8, hnf8⟩ : ∃ v : ℚ, v = round32 (nf7 * nf7) := ⟨_, rfl⟩
  obtain ⟨ne8, hne8⟩ : ∃ v : ℚ, v = ne7 * ne7 := ⟨_, rfl⟩
  have nm8 : |ne8| ≤ (1 : ℚ) := by rw [hne8]; exact mag_mul nm7 nm7 (by norm_num)
  have nr8 : |nf8 - ne8| ≤ (61455/68719476736 : ℚ) := by rw [hnf8, hne8]; exact st_mul nr7 nr7 nm7 nm7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf9, hnf9⟩ : ∃ v : ℚ, v = round32 (nf8 * nf6) := ⟨_, rfl⟩
  obtain ⟨ne9, hne9⟩ : ∃ v : ℚ, v = ne8 * ne6 := ⟨_, rfl⟩
  have nm9 : |ne9| ≤ (1 : ℚ) := by rw [hne9]; exact mag_mul nm8 nm6 (by norm_num)
  have nr9 : |nf9 - ne9| ≤ (77843/68719476736 : ℚ) := by rw [hnf9, hne9]; exact st_mul nr8 nr6 nm8 nm6 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf10, hnf10⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - nf6) := ⟨_, rfl⟩
  obtain ⟨ne10, hne10⟩ : ∃ v : ℚ, v = (1 : ℚ) - ne6 := ⟨_, rfl⟩
  have nm10 : |ne10| ≤ (2 : ℚ) := by rw [hne10]; exact mag_sub nm3 nm6 (by norm_num)
  have nr10 : |nf10 - ne10| ≤ (5121/17179869184 : ℚ) := by rw [hnf10, hne10]; exact st_sub nr3 nr6 nm3 nm6 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf11, hnf11⟩ : ∃ v : ℚ, v = round32 (nf6 - nf7) := ⟨_, rfl⟩
  obtain ⟨ne11, hne11⟩ : ∃ v : ℚ, v = ne6 - ne7 := ⟨_, rfl⟩
  have nm11 : |ne11| ≤ (2 : ℚ) := by rw [hne11]; exact mag_sub nm6 nm7 (by norm_num)
  have nr11 : |nf11 - ne11| ≤ (49163/68719476736 : ℚ) := by rw [hnf11, hne11]; exact st_sub nr6 nr7 nm6 nm7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf12, hnf12⟩ : ∃ v : ℚ, v = round32 (b * nf11) := ⟨_, rfl⟩
  obtain ⟨ne12, hne12⟩ : ∃ v : ℚ, v = b * ne11 := ⟨_, rfl⟩
  have nm12 : |ne12| ≤ (7 : ℚ) := by rw [hne12]; exact mag_mul mb nm11 (by norm_num)
  have nr12 : |nf12 - ne12| ≤ (200743/68719476736 : ℚ) := by rw [hnf12, hne12]; exact st_mul nr0 nr11 mb nm11 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf13, hnf13⟩ : ∃ v : ℚ, v = round32 (nf10 + nf12) := ⟨_, rfl⟩
  obtain ⟨ne13, hne13⟩ : ∃ v : ℚ, v = ne10 + ne12 := ⟨_, rfl⟩
  have nm13 : |ne13| ≤ (9 : ℚ) := by rw [hne13]; exact mag_add nm10 nm12 (by norm_num)
  have nr13 : |nf13 - ne13| ≤ (64523/17179869184 : ℚ) := by rw [hnf13, hne13]; exact st_add nr10 nr12 nm10 nm12 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf14, hnf14⟩ : ∃ v : ℚ, v = round32 (nf7 - nf9) := ⟨_, rfl⟩
  obtain ⟨ne14, hne14⟩ : ∃ v : ℚ, v = ne7 - ne9 := ⟨_, rfl⟩
  have nm14 : |ne14| ≤ (2 : ℚ) := by rw [hne14]; exact mag_sub nm7 nm9 (by norm_num)
  have nr14 : |nf14 - ne14| ≤ (114715/68719476736 : ℚ) := by rw [hnf14, hne14]; exact st_sub nr7 nr9 nm7 nm9 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf15, hnf15⟩ : ∃ v : ℚ, v = round32 (c * nf14) := ⟨_, rfl⟩
  obtain ⟨ne15, hne15⟩ : ∃ v : ℚ, v = c * ne14 := ⟨_, rfl⟩
  have nm15 : |ne15| ≤ (7 : ℚ) := by rw [hne15]; exact mag_mul mc nm14 (by norm_num)
  have nr15 : |nf15 - ne15| ≤ (430175/68719476736 : ℚ) := by rw [hnf15, hne15]; exact st_mul nr1 nr14 mc nm14 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf16, hnf16⟩ : ∃ v : ℚ, v = round32 (nf13 + nf15) := ⟨_, rfl⟩
  obtain ⟨ne16, hne16⟩ : ∃ v : ℚ, v = ne13 + ne15 := ⟨_, rfl⟩
  have nm16 : |ne16| ≤ (16 : ℚ) := by rw [hne16]; exact mag_add nm13 nm15 (by norm_num)
  have nr16 : |nf16 - ne16| ≤ (188451/17179869184 : ℚ) := by rw [hnf16, hne16]; exact st_add nr13 nr15 nm13 nm15 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf17, hnf17⟩ : ∃ v : ℚ, v = round32 (g * nf9) := ⟨_, rfl⟩
  obtain ⟨ne17, hne17⟩ : ∃ v : ℚ, v = g * ne9 := ⟨_, rfl⟩
  have nm17 : |ne17| ≤ (7/2 : ℚ) := by rw [hne17]; exact mag_mul mg nm9 (by norm_num)
  have nr17 : |nf17 - ne17| ≤ (286787/68719476736 : ℚ) := by rw [hnf17, hne17]; exact st_mul nr2 nr9 mg nm9 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨nf18, hnf18⟩ : ∃ v : ℚ, v = round32 (nf16 + nf17) := ⟨_, rfl⟩
  obtain ⟨ne18, hne18⟩ : ∃ v : ℚ, v = ne16 + ne17 := ⟨_, rfl⟩
  have nm18 : |ne18| ≤ (39/2 : ℚ) := by rw [hne18]; exact mag_add nm16 nm17 (by norm_num)
  have nr18 : |nf18 - ne18| ≤ (70029/4294967296 : ℚ) := by rw [hnf18, hne18]; exact st_add nr16 nr17 nm16 nm17 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact nr18
/-- The compiled basis is within `(1476669/68719476736 : ℚ)` (about 2.1e-5) of the exact `profile`. -/
theorem basis32_error (b c g μ : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 7/2) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 7/2) (hg0 : 0 ≤ g) (hg1 : g ≤ 7/2) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |basis32 b c g μ - profile b c g μ| ≤ (1476669/68719476736 : ℚ) := by
  have mb : |b| ≤ 7/2 := abs_le.mpr ⟨by linarith, hb1⟩
  have mc : |c| ≤ 7/2 := abs_le.mpr ⟨by linarith, hc1⟩
  have mg : |g| ≤ 7/2 := abs_le.mpr ⟨by linarith, hg1⟩
  have hn := numC_mem (x := 1 - μ) hb0 hb1 hc0 hc1 hg0 hg1 (by linarith) (by linarith)
  have mn : |numC b c g (1 - μ)| ≤ 7/2 := abs_le.mpr ⟨by linarith, hn.2⟩
  have lo : (5/6 : ℚ) ≤ |normalizer b c g| :=
    le_abs.mpr (Or.inl (normalizer_ge hb0 hc0 hg0))
  rw [profile_eq]
  unfold basis32
  exact st_div (num32_error b c g μ mb mc mg hμ0 hμ1)
    (den32_error b c g mb mc mg) mn lo (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [u32q, eta32q, pow2])

theorem profile_mag {b c g μ : ℚ} (hb0 : 0 ≤ b) (hb1 : b ≤ 7/2) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 7/2) (hg0 : 0 ≤ g) (hg1 : g ≤ 7/2) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |profile b c g μ| ≤ 21/5 := by
  have hn := numC_mem (x := 1 - μ) hb0 hb1 hc0 hc1 hg0 hg1 (by linarith) (by linarith)
  rw [profile_eq]
  exact mag_div (abs_le.mpr ⟨by linarith, hn.2⟩)
    (le_abs.mpr (Or.inl (normalizer_ge hb0 hc0 hg0))) (by norm_num) (by norm_num)

/-- The compiled anchored profile (`lbs_skin_profile` after the coefficients) is within
`(4986223/17179869184 : ℚ)` (about 2.9e-4 absolute) of the exact `anchored`, for every coefficient set the clamp of
`lbs_skin_coef` produces (`b, c, g ∈ [1/100, 7/2]`, here `[0, 7/2]`) and every float cosine pair
in `[0, 1]`. The anchored product reaches about 18 · 1.5 at grazing, so this is a few 1e-5
relative there. -/
theorem anchored32_error (b c g mi mo : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 7/2) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 7/2) (hg0 : 0 ≤ g) (hg1 : g ≤ 7/2) (hmi0 : 0 ≤ mi) (hmi1 : mi ≤ 1)
    (hmo0 : 0 ≤ mo) (hmo1 : mo ≤ 1) :
    |anchored32 b c g mi mo - anchored b c g mi mo| ≤ (4986223/17179869184 : ℚ) := by
  have mb : |b| ≤ 7/2 := abs_le.mpr ⟨by linarith, hb1⟩
  have mc : |c| ≤ 7/2 := abs_le.mpr ⟨by linarith, hc1⟩
  have mg : |g| ≤ 7/2 := abs_le.mpr ⟨by linarith, hg1⟩
  have ri := basis32_error b c g mi hb0 hb1 hc0 hc1 hg0 hg1 hmi0 hmi1
  have ro := basis32_error b c g mo hb0 hb1 hc0 hc1 hg0 hg1 hmo0 hmo1
  have mi' := profile_mag hb0 hb1 hc0 hc1 hg0 hg1 hmi0 hmi1
  have mo' := profile_mag hb0 hb1 hc0 hc1 hg0 hg1 hmo0 hmo1
  have rd := den32_error b c g mb mc mg
  have md := normalizer_le mb mc mg
  have rg : |round32 (1083004/1000000) - (1083004/1000000 : ℚ)| ≤ (1109/17179869184 : ℚ) :=
    st_const _ (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have mgn : |(1083004/1000000 : ℚ)| ≤ 1083004/1000000 := by norm_num
  have rp : |round32 (basis32 b c g mi * basis32 b c g mo) - profile b c g mi * profile b c g mo|
      ≤ (12476369/68719476736 : ℚ) := st_mul ri ro mi' mo' (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have mp : |profile b c g mi * profile b c g mo| ≤ 441/25 := mag_mul mi' mo' (by norm_num)
  have ra : |round32 (den32 b c g * round32 (1083004/1000000)) -
      normalizer b c g * (1083004/1000000)| ≤ (37281/68719476736 : ℚ) :=
    st_mul rd rg md mgn (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have ma : |normalizer b c g * (1083004/1000000)| ≤ (1537/1000 : ℚ) := mag_mul md mgn (by norm_num)
  unfold anchored32 anchored normalGain
  exact st_mul rp ra mp ma (by norm_num) (by norm_num [u32q, eta32q, pow2])

/-! ### Schlick endpoints on the whole unit square -/

theorem mag_max {x y X Y Z : ℚ} (hX : |x| ≤ X) (hY : |y| ≤ Y) (hXZ : X ≤ Z) (hYZ : Y ≤ Z) :
    |max x y| ≤ Z := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem err_max {x x' y y' ex ey E : ℚ} (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (h1 : ex ≤ E) (h2 : ey ≤ E) : |max x' y' - max x y| ≤ E :=
  (abs_max_sub_max_le_max x' y' x y).trans (max_le (hx.trans h1) (hy.trans h2))

theorem err_min {x x' y y' ex ey E : ℚ} (hx : |x' - x| ≤ ex) (hy : |y' - y| ≤ ey)
    (h1 : ex ≤ E) (h2 : ey ≤ E) : |min x' y' - min x y| ≤ E :=
  (abs_min_sub_min_le_max x' y' x y).trans (max_le (hx.trans h1) (hy.trans h2))

/-- `lb_a_raw` in binary32 is within `(539993/4294967296 : ℚ)` (about 1.3e-4) of the exact white endpoint on all of
`α, μ ∈ [0, 1]`, including the grazing strip below `1/64` that `aRaw32_error` leaves out. -/
theorem aRaw32_error_unit (α μ : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |aRaw32 α μ - aUpperQ μ α| ≤ (539993/4294967296 : ℚ) ∧ |aUpperQ μ α| ≤ (1021/25 : ℚ) := by
  have mal : |α| ≤ 1 := abs_le.mpr ⟨by linarith, hα1⟩
  have mmu : |μ| ≤ 1 := abs_le.mpr ⟨by linarith, hμ1⟩
  rw [show aUpperQ μ α = ((1 : ℚ) - (((113/100 : ℚ) * (μ / (μ + (31/50 : ℚ)))) * (((max 0 (α - (7/25 : ℚ))) * (max 0 (α - (7/25 : ℚ)))) / ((max 0 (α - (7/25 : ℚ))) + (3/40 : ℚ))))) by unfold aUpperQ; ring]
  unfold aRaw32
  dsimp only
  have ar0 : |α - α| ≤ 0 := by simp
  have ar1 : |μ - μ| ≤ 0 := by simp
  have ar2 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have am2 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  obtain ⟨af3, haf3⟩ : ∃ v : ℚ, v = round32 (7/25 : ℚ) := ⟨_, rfl⟩
  have ar3 : |af3 - (7/25 : ℚ)| ≤ (1147/68719476736 : ℚ) := by rw [haf3]; exact st_const (7/25 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have am3 : |(7/25 : ℚ)| ≤ (7/25 : ℚ) := by norm_num
  obtain ⟨af4, haf4⟩ : ∃ v : ℚ, v = round32 (α - af3) := ⟨_, rfl⟩
  obtain ⟨ae4, hae4⟩ : ∃ v : ℚ, v = α - (7/25 : ℚ) := ⟨_, rfl⟩
  have am4 : |ae4| ≤ (32/25 : ℚ) := by rw [hae4]; exact mag_sub mal am3 (by norm_num)
  have ar4 : |af4 - ae4| ≤ (3195/34359738368 : ℚ) := by rw [haf4, hae4]; exact st_sub ar0 ar3 mal am3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨af5, haf5⟩ : ∃ v : ℚ, v = max 0 af4 := ⟨_, rfl⟩
  obtain ⟨ae5, hae5⟩ : ∃ v : ℚ, v = max 0 ae4 := ⟨_, rfl⟩
  have am5 : |ae5| ≤ (32/25 : ℚ) := by rw [hae5, abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) ((le_abs_self _).trans am4)
  have ar5 : |af5 - ae5| ≤ (3195/34359738368 : ℚ) := by rw [haf5, hae5]; exact (max0_lipschitz _ _).trans ar4
  have ann5 : 0 ≤ ae5 := by rw [hae5]; exact le_max_left _ _
  obtain ⟨af6, haf6⟩ : ∃ v : ℚ, v = round32 (31/50 : ℚ) := ⟨_, rfl⟩
  have ar6 : |af6 - (31/50 : ℚ)| ≤ (635/17179869184 : ℚ) := by rw [haf6]; exact st_const (31/50 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have am6 : |(31/50 : ℚ)| ≤ (31/50 : ℚ) := by norm_num
  obtain ⟨af7, haf7⟩ : ∃ v : ℚ, v = round32 (μ + af6) := ⟨_, rfl⟩
  obtain ⟨ae7, hae7⟩ : ∃ v : ℚ, v = μ + (31/50 : ℚ) := ⟨_, rfl⟩
  have am7 : |ae7| ≤ (81/50 : ℚ) := by rw [hae7]; exact mag_add mmu am6 (by norm_num)
  have ar7 : |af7 - ae7| ≤ (1147/8589934592 : ℚ) := by rw [haf7, hae7]; exact st_add ar1 ar6 mmu am6 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have alo_ae7 : (31/50 : ℚ) ≤ |ae7| := le_abs.mpr (Or.inl (by rw [hae7]; linarith))
  obtain ⟨af8, haf8⟩ : ∃ v : ℚ, v = round32 (μ / af7) := ⟨_, rfl⟩
  obtain ⟨ae8, hae8⟩ : ∃ v : ℚ, v = μ / ae7 := ⟨_, rfl⟩
  have am8 : |ae8| ≤ (1613/1000 : ℚ) := by rw [hae8]; exact mag_div mmu alo_ae7 (by norm_num) (by norm_num)
  have ar8 : |af8 - ae8| ≤ (15239/34359738368 : ℚ) := by rw [haf8, hae8]; exact st_div ar1 ar7 mmu alo_ae7 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨af9, haf9⟩ : ∃ v : ℚ, v = round32 (af5 * af5) := ⟨_, rfl⟩
  obtain ⟨ae9, hae9⟩ : ∃ v : ℚ, v = ae5 * ae5 := ⟨_, rfl⟩
  have am9 : |ae9| ≤ (1639/1000 : ℚ) := by rw [hae9]; exact mag_mul am5 am5 (by norm_num)
  have ar9 : |af9 - ae9| ≤ (11535/34359738368 : ℚ) := by rw [haf9, hae9]; exact st_mul ar5 ar5 am5 am5 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨af10, haf10⟩ : ∃ v : ℚ, v = round32 (3/40 : ℚ) := ⟨_, rfl⟩
  have ar10 : |af10 - (3/40 : ℚ)| ≤ (77/17179869184 : ℚ) := by rw [haf10]; exact st_const (3/40 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have am10 : |(3/40 : ℚ)| ≤ (3/40 : ℚ) := by norm_num
  obtain ⟨af11, haf11⟩ : ∃ v : ℚ, v = round32 (af5 + af10) := ⟨_, rfl⟩
  obtain ⟨ae11, hae11⟩ : ∃ v : ℚ, v = ae5 + (3/40 : ℚ) := ⟨_, rfl⟩
  have am11 : |ae11| ≤ (271/200 : ℚ) := by rw [hae11]; exact mag_add am5 am10 (by norm_num)
  have ar11 : |af11 - ae11| ≤ (12249/68719476736 : ℚ) := by rw [haf11, hae11]; exact st_add ar5 ar10 am5 am10 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have alo_ae11 : (3/40 : ℚ) ≤ |ae11| := le_abs.mpr (Or.inl (by rw [hae11]; linarith [ann5]))
  obtain ⟨af12, haf12⟩ : ∃ v : ℚ, v = round32 (af9 / af11) := ⟨_, rfl⟩
  obtain ⟨ae12, hae12⟩ : ∃ v : ℚ, v = ae9 / ae11 := ⟨_, rfl⟩
  have am12 : |ae12| ≤ (10927/500 : ℚ) := by rw [hae12]; exact mag_div am9 alo_ae11 (by norm_num) (by norm_num)
  have ar12 : |af12 - ae12| ≤ (1983109/34359738368 : ℚ) := by rw [haf12, hae12]; exact st_div ar9 ar11 am9 alo_ae11 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨af13, haf13⟩ : ∃ v : ℚ, v = round32 (113/100 : ℚ) := ⟨_, rfl⟩
  have ar13 : |af13 - (113/100 : ℚ)| ≤ (4629/68719476736 : ℚ) := by rw [haf13]; exact st_const (113/100 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have am13 : |(113/100 : ℚ)| ≤ (113/100 : ℚ) := by norm_num
  obtain ⟨af14, haf14⟩ : ∃ v : ℚ, v = round32 (af13 * af8) := ⟨_, rfl⟩
  obtain ⟨ae14, hae14⟩ : ∃ v : ℚ, v = (113/100 : ℚ) * ae8 := ⟨_, rfl⟩
  have am14 : |ae14| ≤ (1823/1000 : ℚ) := by rw [hae14]; exact mag_mul am13 am8 (by norm_num)
  have ar14 : |af14 - ae14| ≤ (49373/68719476736 : ℚ) := by rw [haf14, hae14]; exact st_mul ar13 ar8 am13 am8 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨af15, haf15⟩ : ∃ v : ℚ, v = round32 (af14 * af12) := ⟨_, rfl⟩
  obtain ⟨ae15, hae15⟩ : ∃ v : ℚ, v = ae14 * ae12 := ⟨_, rfl⟩
  have am15 : |ae15| ≤ (996/25 : ℚ) := by rw [hae15]; exact mag_mul am14 am12 (by norm_num)
  have ar15 : |af15 - ae15| ≤ (4236303/34359738368 : ℚ) := by rw [haf15, hae15]; exact st_mul ar14 ar12 am14 am12 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨af16, haf16⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - af15) := ⟨_, rfl⟩
  obtain ⟨ae16, hae16⟩ : ∃ v : ℚ, v = (1 : ℚ) - ae15 := ⟨_, rfl⟩
  have am16 : |ae16| ≤ (1021/25 : ℚ) := by rw [hae16]; exact mag_sub am2 am15 (by norm_num)
  have ar16 : |af16 - ae16| ≤ (539993/4294967296 : ℚ) := by rw [haf16, hae16]; exact st_sub ar2 ar15 am2 am15 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ⟨ar16, am16⟩

/-- `lb_b_raw` in binary32 is within `(9020383/68719476736 : ℚ)` (about 1.3e-4) of the exact black endpoint on all of
`α, μ ∈ [0, 1]`. -/
theorem bRaw32_error_unit (α μ : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |bRaw32 α μ - bCornerQ μ α μ| ≤ (9020383/68719476736 : ℚ) ∧ |bCornerQ μ α μ| ≤ (1343/1000 : ℚ) := by
  have mal : |α| ≤ 1 := abs_le.mpr ⟨by linarith, hα1⟩
  have mmu : |μ| ≤ 1 := abs_le.mpr ⟨by linarith, hμ1⟩
  rw [show bCornerQ μ α μ = ((((17/1000 : ℚ) + ((11/250 : ℚ) * ((1 : ℚ) - μ))) + ((61/500 : ℚ) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ)))) + (((((29/25 : ℚ) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * (((1 : ℚ) - μ) * ((1 : ℚ) - μ))) * ((1 : ℚ) - μ)) / ((1 : ℚ) + ((((37/50 : ℚ) * α) + (((77/10 : ℚ) * α) * α)) / (μ + (87/1000 : ℚ)))))) by unfold bCornerQ; ring]
  unfold bRaw32
  dsimp only
  have br0 : |α - α| ≤ 0 := by simp
  have br1 : |μ - μ| ≤ 0 := by simp
  have br2 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have bm2 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  obtain ⟨bf3, hbf3⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - μ) := ⟨_, rfl⟩
  obtain ⟨be3, hbe3⟩ : ∃ v : ℚ, v = (1 : ℚ) - μ := ⟨_, rfl⟩
  have bm3 : |be3| ≤ (1 : ℚ) := by rw [hbe3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have br3 : |bf3 - be3| ≤ (4097/68719476736 : ℚ) := by rw [hbf3, hbe3]; exact st_round (Q := (1 : ℚ)) (by rw [← hbe3]; exact bm3) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bo0 : 0 ≤ be3 := by rw [hbe3]; linarith
  obtain ⟨bf4, hbf4⟩ : ∃ v : ℚ, v = round32 (bf3 * bf3) := ⟨_, rfl⟩
  obtain ⟨be4, hbe4⟩ : ∃ v : ℚ, v = be3 * be3 := ⟨_, rfl⟩
  have bm4 : |be4| ≤ (1 : ℚ) := by rw [hbe4]; exact mag_mul bm3 bm3 (by norm_num)
  have br4 : |bf4 - be4| ≤ (12291/68719476736 : ℚ) := by rw [hbf4, hbe4]; exact st_mul br3 br3 bm3 bm3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf5, hbf5⟩ : ∃ v : ℚ, v = round32 (17/1000 : ℚ) := ⟨_, rfl⟩
  have br5 : |bf5 - (17/1000 : ℚ)| ≤ (35/34359738368 : ℚ) := by rw [hbf5]; exact st_const (17/1000 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bm5 : |(17/1000 : ℚ)| ≤ (17/1000 : ℚ) := by norm_num
  obtain ⟨bf6, hbf6⟩ : ∃ v : ℚ, v = round32 (11/250 : ℚ) := ⟨_, rfl⟩
  have br6 : |bf6 - (11/250 : ℚ)| ≤ (181/68719476736 : ℚ) := by rw [hbf6]; exact st_const (11/250 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bm6 : |(11/250 : ℚ)| ≤ (11/250 : ℚ) := by norm_num
  obtain ⟨bf7, hbf7⟩ : ∃ v : ℚ, v = round32 (bf6 * bf3) := ⟨_, rfl⟩
  obtain ⟨be7, hbe7⟩ : ∃ v : ℚ, v = (11/250 : ℚ) * be3 := ⟨_, rfl⟩
  have bm7 : |be7| ≤ (11/250 : ℚ) := by rw [hbe7]; exact mag_mul bm6 bm3 (by norm_num)
  have br7 : |bf7 - be7| ≤ (271/34359738368 : ℚ) := by rw [hbf7, hbe7]; exact st_mul br6 br3 bm6 bm3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf8, hbf8⟩ : ∃ v : ℚ, v = round32 (bf5 + bf7) := ⟨_, rfl⟩
  obtain ⟨be8, hbe8⟩ : ∃ v : ℚ, v = (17/1000 : ℚ) + be7 := ⟨_, rfl⟩
  have bm8 : |be8| ≤ (61/1000 : ℚ) := by rw [hbe8]; exact mag_add bm5 bm7 (by norm_num)
  have br8 : |bf8 - be8| ≤ (431/34359738368 : ℚ) := by rw [hbf8, hbe8]; exact st_add br5 br7 bm5 bm7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf9, hbf9⟩ : ∃ v : ℚ, v = round32 (61/500 : ℚ) := ⟨_, rfl⟩
  have br9 : |bf9 - (61/500 : ℚ)| ≤ (125/17179869184 : ℚ) := by rw [hbf9]; exact st_const (61/500 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bm9 : |(61/500 : ℚ)| ≤ (61/500 : ℚ) := by norm_num
  obtain ⟨bf10, hbf10⟩ : ∃ v : ℚ, v = round32 (bf9 * bf4) := ⟨_, rfl⟩
  obtain ⟨be10, hbe10⟩ : ∃ v : ℚ, v = (61/500 : ℚ) * be4 := ⟨_, rfl⟩
  have bm10 : |be10| ≤ (61/500 : ℚ) := by rw [hbe10]; exact mag_mul bm9 bm4 (by norm_num)
  have br10 : |bf10 - be10| ≤ (625/17179869184 : ℚ) := by rw [hbf10, hbe10]; exact st_mul br9 br4 bm9 bm4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf11, hbf11⟩ : ∃ v : ℚ, v = round32 (bf8 + bf10) := ⟨_, rfl⟩
  obtain ⟨be11, hbe11⟩ : ∃ v : ℚ, v = be8 + be10 := ⟨_, rfl⟩
  have bm11 : |be11| ≤ (183/1000 : ℚ) := by rw [hbe11]; exact mag_add bm8 bm10 (by norm_num)
  have br11 : |bf11 - be11| ≤ (257/4294967296 : ℚ) := by rw [hbf11, hbe11]; exact st_add br8 br10 bm8 bm10 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf12, hbf12⟩ : ∃ v : ℚ, v = round32 (29/25 : ℚ) := ⟨_, rfl⟩
  have br12 : |bf12 - (29/25 : ℚ)| ≤ (297/4294967296 : ℚ) := by rw [hbf12]; exact st_const (29/25 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bm12 : |(29/25 : ℚ)| ≤ (29/25 : ℚ) := by norm_num
  obtain ⟨bf13, hbf13⟩ : ∃ v : ℚ, v = round32 (bf12 * bf4) := ⟨_, rfl⟩
  obtain ⟨be13, hbe13⟩ : ∃ v : ℚ, v = (29/25 : ℚ) * be4 := ⟨_, rfl⟩
  have bm13 : |be13| ≤ (29/25 : ℚ) := by rw [hbe13]; exact mag_mul bm12 bm4 (by norm_num)
  have br13 : |bf13 - be13| ≤ (23761/68719476736 : ℚ) := by rw [hbf13, hbe13]; exact st_mul br12 br4 bm12 bm4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf14, hbf14⟩ : ∃ v : ℚ, v = round32 (bf13 * bf4) := ⟨_, rfl⟩
  obtain ⟨be14, hbe14⟩ : ∃ v : ℚ, v = be13 * be4 := ⟨_, rfl⟩
  have bm14 : |be14| ≤ (29/25 : ℚ) := by rw [hbe14]; exact mag_mul bm13 bm4 (by norm_num)
  have br14 : |bf14 - be14| ≤ (21385/34359738368 : ℚ) := by rw [hbf14, hbe14]; exact st_mul br13 br4 bm13 bm4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf15, hbf15⟩ : ∃ v : ℚ, v = round32 (bf14 * bf3) := ⟨_, rfl⟩
  obtain ⟨be15, hbe15⟩ : ∃ v : ℚ, v = be14 * be3 := ⟨_, rfl⟩
  have bm15 : |be15| ≤ (29/25 : ℚ) := by rw [hbe15]; exact mag_mul bm14 bm3 (by norm_num)
  have br15 : |bf15 - be15| ≤ (26137/34359738368 : ℚ) := by rw [hbf15, hbe15]; exact st_mul br14 br3 bm14 bm3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf16, hbf16⟩ : ∃ v : ℚ, v = round32 (37/50 : ℚ) := ⟨_, rfl⟩
  have br16 : |bf16 - (37/50 : ℚ)| ≤ (379/8589934592 : ℚ) := by rw [hbf16]; exact st_const (37/50 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bm16 : |(37/50 : ℚ)| ≤ (37/50 : ℚ) := by norm_num
  obtain ⟨bf17, hbf17⟩ : ∃ v : ℚ, v = round32 (bf16 * α) := ⟨_, rfl⟩
  obtain ⟨be17, hbe17⟩ : ∃ v : ℚ, v = (37/50 : ℚ) * α := ⟨_, rfl⟩
  have bm17 : |be17| ≤ (37/50 : ℚ) := by rw [hbe17]; exact mag_mul bm16 mal (by norm_num)
  have br17 : |bf17 - be17| ≤ (379/4294967296 : ℚ) := by rw [hbf17, hbe17]; exact st_mul br16 br0 bm16 mal (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf18, hbf18⟩ : ∃ v : ℚ, v = round32 (77/10 : ℚ) := ⟨_, rfl⟩
  have br18 : |bf18 - (77/10 : ℚ)| ≤ (7885/17179869184 : ℚ) := by rw [hbf18]; exact st_const (77/10 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bm18 : |(77/10 : ℚ)| ≤ (77/10 : ℚ) := by norm_num
  obtain ⟨bf19, hbf19⟩ : ∃ v : ℚ, v = round32 (bf18 * α) := ⟨_, rfl⟩
  obtain ⟨be19, hbe19⟩ : ∃ v : ℚ, v = (77/10 : ℚ) * α := ⟨_, rfl⟩
  have bm19 : |be19| ≤ (77/10 : ℚ) := by rw [hbe19]; exact mag_mul bm18 mal (by norm_num)
  have br19 : |bf19 - be19| ≤ (7885/8589934592 : ℚ) := by rw [hbf19, hbe19]; exact st_mul br18 br0 bm18 mal (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf20, hbf20⟩ : ∃ v : ℚ, v = round32 (bf19 * α) := ⟨_, rfl⟩
  obtain ⟨be20, hbe20⟩ : ∃ v : ℚ, v = be19 * α := ⟨_, rfl⟩
  have bm20 : |be20| ≤ (77/10 : ℚ) := by rw [hbe20]; exact mag_mul bm19 mal (by norm_num)
  have br20 : |bf20 - be20| ≤ (23655/17179869184 : ℚ) := by rw [hbf20, hbe20]; exact st_mul br19 br0 bm19 mal (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf21, hbf21⟩ : ∃ v : ℚ, v = round32 (bf17 + bf20) := ⟨_, rfl⟩
  obtain ⟨be21, hbe21⟩ : ∃ v : ℚ, v = be17 + be20 := ⟨_, rfl⟩
  have bm21 : |be21| ≤ (211/25 : ℚ) := by rw [hbe21]; exact mag_add bm17 bm20 (by norm_num)
  have br21 : |bf21 - be21| ≤ (135255/68719476736 : ℚ) := by rw [hbf21, hbe21]; exact st_add br17 br20 bm17 bm20 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf22, hbf22⟩ : ∃ v : ℚ, v = round32 (87/1000 : ℚ) := ⟨_, rfl⟩
  have br22 : |bf22 - (87/1000 : ℚ)| ≤ (357/68719476736 : ℚ) := by rw [hbf22]; exact st_const (87/1000 : ℚ) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bm22 : |(87/1000 : ℚ)| ≤ (87/1000 : ℚ) := by norm_num
  obtain ⟨bf23, hbf23⟩ : ∃ v : ℚ, v = round32 (μ + bf22) := ⟨_, rfl⟩
  obtain ⟨be23, hbe23⟩ : ∃ v : ℚ, v = μ + (87/1000 : ℚ) := ⟨_, rfl⟩
  have bm23 : |be23| ≤ (1087/1000 : ℚ) := by rw [hbe23]; exact mag_add mmu bm22 (by norm_num)
  have br23 : |bf23 - be23| ≤ (2405/34359738368 : ℚ) := by rw [hbf23, hbe23]; exact st_add br1 br22 mmu bm22 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have blo_be23 : (87/1000 : ℚ) ≤ |be23| := le_abs.mpr (Or.inl (by rw [hbe23]; linarith))
  have bsc0 : 0 ≤ be21 := by rw [hbe21, hbe17, hbe20, hbe19]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 77/10) hα0) hα0, mul_nonneg (by norm_num : (0:ℚ) ≤ 37/50) hα0]
  have bmd0 : 0 < be23 := by rw [hbe23]; linarith
  obtain ⟨bf24, hbf24⟩ : ∃ v : ℚ, v = round32 (bf21 / bf23) := ⟨_, rfl⟩
  obtain ⟨be24, hbe24⟩ : ∃ v : ℚ, v = be21 / be23 := ⟨_, rfl⟩
  have bm24 : |be24| ≤ (24253/250 : ℚ) := by rw [hbe24]; exact mag_div bm21 blo_be23 (by norm_num) (by norm_num)
  have br24 : |bf24 - be24| ≤ (7315537/68719476736 : ℚ) := by rw [hbf24, hbe24]; exact st_div br21 br23 bm21 blo_be23 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have bq0 : 0 ≤ be24 := by rw [hbe24]; exact div_nonneg bsc0 bmd0.le
  obtain ⟨bf25, hbf25⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) + bf24) := ⟨_, rfl⟩
  obtain ⟨be25, hbe25⟩ : ∃ v : ℚ, v = (1 : ℚ) + be24 := ⟨_, rfl⟩
  have bm25 : |be25| ≤ (24503/250 : ℚ) := by rw [hbe25]; exact mag_add bm2 bm24 (by norm_num)
  have br25 : |bf25 - be25| ≤ (7716995/68719476736 : ℚ) := by rw [hbf25, hbe25]; exact st_add br2 br24 bm2 bm24 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have blo_be25 : (1 : ℚ) ≤ |be25| := le_abs.mpr (Or.inl (by rw [hbe25]; linarith))
  obtain ⟨bf26, hbf26⟩ : ∃ v : ℚ, v = round32 (bf15 / bf25) := ⟨_, rfl⟩
  obtain ⟨be26, hbe26⟩ : ∃ v : ℚ, v = be15 / be25 := ⟨_, rfl⟩
  have bm26 : |be26| ≤ (29/25 : ℚ) := by rw [hbe26]; exact mag_div bm15 blo_be25 (by norm_num) (by norm_num)
  have br26 : |bf26 - be26| ≤ (9010769/68719476736 : ℚ) := by rw [hbf26, hbe26]; exact st_div br15 br25 bm15 blo_be25 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨bf27, hbf27⟩ : ∃ v : ℚ, v = round32 (bf11 + bf26) := ⟨_, rfl⟩
  obtain ⟨be27, hbe27⟩ : ∃ v : ℚ, v = be11 + be26 := ⟨_, rfl⟩
  have bm27 : |be27| ≤ (1343/1000 : ℚ) := by rw [hbe27]; exact mag_add bm11 bm26 (by norm_num)
  have br27 : |bf27 - be27| ≤ (9020383/68719476736 : ℚ) := by rw [hbf27, hbe27]; exact st_add br11 br26 bm11 bm26 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact ⟨br27, bm27⟩

/-! ### Grazing strip pass (`lbs_strip_pass`) -/

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_strip_pass: the direct strip
`(1.0f - f0) * (x / (1.0f + x))` with `x = 4.0f * a`. -/
def strip32 (a f0 : ℚ) : ℚ :=
  let x := round32 (4 * a)
  round32 (round32 (1 - f0) * round32 (x / round32 (1 + x)))

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_strip_pass: the fade `2.0f - 64.0f * mu`. -/
def fade32 (μ : ℚ) : ℚ := round32 (2 - round32 (64 * μ))

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_strip_pass: the recomputed guard pass
`fmaxf(0, 1 - fmaxf(9 - 512 mu, f0 * lb_a_raw + (1 - f0) * lb_b_raw))`. -/
def prev32 (a f0 μ : ℚ) : ℚ :=
  max 0 (round32 (1 - max (round32 (9 - round32 (512 * μ)))
    (round32 (round32 (f0 * aRaw32 a μ) + round32 (round32 (1 - f0) * bRaw32 a μ)))))

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_strip_pass, branch for branch. Every threshold
is a binary32 number, so the float and exact branches agree. -/
def stripPass32 (a f0 μ pass : ℚ) : ℚ :=
  if μ < 1/16384 then pass
  else if ¬(a < 5/64 ∧ μ ≤ 11/128) ∧ 1/32 ≤ μ then pass
  else if ¬(a < 5/64 ∧ μ ≤ 11/128) ∧ μ ≤ 1/64 then strip32 a f0
  else if a < 5/64 ∧ μ ≤ 11/128 then max (prev32 a f0 μ) (strip32 a f0)
  else max (prev32 a f0 μ) (min (fade32 μ) (strip32 a f0))

/-- SPEC: EXT-004 skin, the exact pass of `lbs_strip_pass` with the layer's pass `pass` and the
recomputed guard pass `prev`. -/
def stripC (a f0 μ pass prev : ℚ) : ℚ :=
  let s := (1 - f0) * (4 * a / (1 + 4 * a))
  if μ < 1/16384 then pass
  else if ¬(a < 5/64 ∧ μ ≤ 11/128) ∧ 1/32 ≤ μ then pass
  else if ¬(a < 5/64 ∧ μ ≤ 11/128) ∧ μ ≤ 1/64 then s
  else if a < 5/64 ∧ μ ≤ 11/128 then max prev s
  else max prev (min (2 - 64 * μ) s)

/-- SPEC: EXT-004 skin, the exact guard pass `lbs_strip_pass` recomputes. -/
def prevQ (a f0 μ : ℚ) : ℚ := grazingPass μ (f0 * aUpperQ μ a + (1 - f0) * bCornerQ μ a μ)

theorem strip32_error (a f0 : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hf0 : 0 ≤ f0) (hf1 : f0 ≤ 1) :
    |strip32 a f0 - (1 - f0) * (4 * a / (1 + 4 * a))| ≤ (47107/17179869184 : ℚ) := by
  have ma : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  have mf0 : |f0| ≤ 1 := abs_le.mpr ⟨by linarith, hf1⟩
  unfold strip32
  dsimp only
  have sr0 : |a - a| ≤ 0 := by simp
  have sr1 : |f0 - f0| ≤ 0 := by simp
  have sr2 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have sm2 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  have sr3 : |(4 : ℚ) - (4 : ℚ)| ≤ 0 := by simp
  have sm3 : |(4 : ℚ)| ≤ (4 : ℚ) := by norm_num
  obtain ⟨sf4, hsf4⟩ : ∃ v : ℚ, v = round32 ((4 : ℚ) * a) := ⟨_, rfl⟩
  obtain ⟨se4, hse4⟩ : ∃ v : ℚ, v = (4 : ℚ) * a := ⟨_, rfl⟩
  have sm4 : |se4| ≤ (4 : ℚ) := by rw [hse4]; exact mag_mul sm3 ma (by norm_num)
  have sr4 : |sf4 - se4| ≤ (16385/68719476736 : ℚ) := by rw [hsf4, hse4]; exact st_mul sr3 sr0 sm3 ma (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have sx0 : 0 ≤ se4 := by rw [hse4]; linarith
  obtain ⟨sf5, hsf5⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - f0) := ⟨_, rfl⟩
  obtain ⟨se5, hse5⟩ : ∃ v : ℚ, v = (1 : ℚ) - f0 := ⟨_, rfl⟩
  have sm5 : |se5| ≤ (1 : ℚ) := by rw [hse5]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sr5 : |sf5 - se5| ≤ (4097/68719476736 : ℚ) := by rw [hsf5, hse5]; exact st_round (Q := (1 : ℚ)) (by rw [← hse5]; exact sm5) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨sf6, hsf6⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) + sf4) := ⟨_, rfl⟩
  obtain ⟨se6, hse6⟩ : ∃ v : ℚ, v = (1 : ℚ) + se4 := ⟨_, rfl⟩
  have sm6 : |se6| ≤ (5 : ℚ) := by rw [hse6]; exact mag_add sm2 sm4 (by norm_num)
  have sr6 : |sf6 - se6| ≤ (18433/34359738368 : ℚ) := by rw [hsf6, hse6]; exact st_add sr2 sr4 sm2 sm4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have slo_se6 : (1 : ℚ) ≤ |se6| := le_abs.mpr (Or.inl (by rw [hse6]; linarith))
  obtain ⟨sf7, hsf7⟩ : ∃ v : ℚ, v = round32 (sf4 / sf6) := ⟨_, rfl⟩
  obtain ⟨se7, hse7⟩ : ∃ v : ℚ, v = se4 / se6 := ⟨_, rfl⟩
  have sm7 : |se7| ≤ (1 : ℚ) := by rw [hse7]; rw [abs_of_nonneg (div_nonneg sx0 (by linarith)), div_le_one (by linarith)]; linarith
  have sr7 : |sf7 - se7| ≤ (90117/34359738368 : ℚ) := by rw [hsf7, hse7]; exact st_div sr4 sr6 sm4 slo_se6 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨sf8, hsf8⟩ : ∃ v : ℚ, v = round32 (sf5 * sf7) := ⟨_, rfl⟩
  obtain ⟨se8, hse8⟩ : ∃ v : ℚ, v = se5 * se7 := ⟨_, rfl⟩
  have sm8 : |se8| ≤ (1 : ℚ) := by rw [hse8]; exact mag_mul sm5 sm7 (by norm_num)
  have sr8 : |sf8 - se8| ≤ (47107/17179869184 : ℚ) := by rw [hsf8, hse8]; exact st_mul sr5 sr7 sm5 sm7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact sr8

theorem fade32_error (μ : ℚ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 11/128) :
    |fade32 μ - (2 - 64 * μ)| ≤ (26625/34359738368 : ℚ) := by
  have mmu : |μ| ≤ 11/128 := abs_le.mpr ⟨by linarith, hμ1⟩
  unfold fade32
  have gr0 : |μ - μ| ≤ 0 := by simp
  have gr1 : |(2 : ℚ) - (2 : ℚ)| ≤ 0 := by simp
  have gm1 : |(2 : ℚ)| ≤ (2 : ℚ) := by norm_num
  have gr2 : |(64 : ℚ) - (64 : ℚ)| ≤ 0 := by simp
  have gm2 : |(64 : ℚ)| ≤ (64 : ℚ) := by norm_num
  obtain ⟨gf3, hgf3⟩ : ∃ v : ℚ, v = round32 ((64 : ℚ) * μ) := ⟨_, rfl⟩
  obtain ⟨ge3, hge3⟩ : ∃ v : ℚ, v = (64 : ℚ) * μ := ⟨_, rfl⟩
  have gm3 : |ge3| ≤ (11/2 : ℚ) := by rw [hge3]; exact mag_mul gm2 mmu (by norm_num)
  have gr3 : |gf3 - ge3| ≤ (22529/68719476736 : ℚ) := by rw [hgf3, hge3]; exact st_mul gr2 gr0 gm2 mmu (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨gf4, hgf4⟩ : ∃ v : ℚ, v = round32 ((2 : ℚ) - gf3) := ⟨_, rfl⟩
  obtain ⟨ge4, hge4⟩ : ∃ v : ℚ, v = (2 : ℚ) - ge3 := ⟨_, rfl⟩
  have gm4 : |ge4| ≤ (15/2 : ℚ) := by rw [hge4]; exact mag_sub gm1 gm3 (by norm_num)
  have gr4 : |gf4 - ge4| ≤ (26625/34359738368 : ℚ) := by rw [hgf4, hge4]; exact st_sub gr1 gr3 gm1 gm3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact gr4

theorem prev32_error (a f0 μ : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hf0 : 0 ≤ f0) (hf1 : f0 ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 11/128) :
    |prev32 a f0 μ - prevQ a f0 μ| ≤ (1139533/4294967296 : ℚ) := by
  have mf0 : |f0| ≤ 1 := abs_le.mpr ⟨by linarith, hf1⟩
  have mmu : |μ| ≤ 11/128 := abs_le.mpr ⟨by linarith, hμ1⟩
  obtain ⟨ra, ma⟩ := aRaw32_error_unit a μ ha0 ha1 hμ0 (by linarith)
  obtain ⟨rb, mb⟩ := bRaw32_error_unit a μ ha0 ha1 hμ0 (by linarith)
  unfold prev32 prevQ grazingPass
  have pr0 : |f0 - f0| ≤ 0 := by simp
  have pr1 : |μ - μ| ≤ 0 := by simp
  have pr2 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have pm2 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  have pr3 : |(9 : ℚ) - (9 : ℚ)| ≤ 0 := by simp
  have pm3 : |(9 : ℚ)| ≤ (9 : ℚ) := by norm_num
  have pr4 : |(512 : ℚ) - (512 : ℚ)| ≤ 0 := by simp
  have pm4 : |(512 : ℚ)| ≤ (512 : ℚ) := by norm_num
  obtain ⟨pf5, hpf5⟩ : ∃ v : ℚ, v = round32 (f0 * aRaw32 a μ) := ⟨_, rfl⟩
  obtain ⟨pe5, hpe5⟩ : ∃ v : ℚ, v = f0 * aUpperQ μ a := ⟨_, rfl⟩
  have pm5 : |pe5| ≤ (1021/25 : ℚ) := by rw [hpe5]; exact mag_mul mf0 ma (by norm_num)
  have pr5 : |pf5 - pe5| ≤ (4403585/34359738368 : ℚ) := by rw [hpf5, hpe5]; exact st_mul pr0 ra mf0 ma (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨pf6, hpf6⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - f0) := ⟨_, rfl⟩
  obtain ⟨pe6, hpe6⟩ : ∃ v : ℚ, v = (1 : ℚ) - f0 := ⟨_, rfl⟩
  have pm6 : |pe6| ≤ (1 : ℚ) := by rw [hpe6]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have pr6 : |pf6 - pe6| ≤ (4097/68719476736 : ℚ) := by rw [hpf6, hpe6]; exact st_round (Q := (1 : ℚ)) (by rw [← hpe6]; exact pm6) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨pf7, hpf7⟩ : ∃ v : ℚ, v = round32 (pf6 * bRaw32 a μ) := ⟨_, rfl⟩
  obtain ⟨pe7, hpe7⟩ : ∃ v : ℚ, v = pe6 * bCornerQ μ a μ := ⟨_, rfl⟩
  have pm7 : |pe7| ≤ (1343/1000 : ℚ) := by rw [hpe7]; exact mag_mul pm6 mb (by norm_num)
  have pr7 : |pf7 - pe7| ≤ (9031389/68719476736 : ℚ) := by rw [hpf7, hpe7]; exact st_mul pr6 rb pm6 mb (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨pf8, hpf8⟩ : ∃ v : ℚ, v = round32 (pf5 + pf7) := ⟨_, rfl⟩
  obtain ⟨pe8, hpe8⟩ : ∃ v : ℚ, v = pe5 + pe7 := ⟨_, rfl⟩
  have pm8 : |pe8| ≤ (42183/1000 : ℚ) := by rw [hpe8]; exact mag_add pm5 pm7 (by norm_num)
  have pr8 : |pf8 - pe8| ≤ (9005671/34359738368 : ℚ) := by rw [hpf8, hpe8]; exact st_add pr5 pr7 pm5 pm7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨pf9, hpf9⟩ : ∃ v : ℚ, v = round32 ((512 : ℚ) * μ) := ⟨_, rfl⟩
  obtain ⟨pe9, hpe9⟩ : ∃ v : ℚ, v = (512 : ℚ) * μ := ⟨_, rfl⟩
  have pm9 : |pe9| ≤ (44 : ℚ) := by rw [hpe9]; exact mag_mul pm4 mmu (by norm_num)
  have pr9 : |pf9 - pe9| ≤ (180225/68719476736 : ℚ) := by rw [hpf9, hpe9]; exact st_mul pr4 pr1 pm4 mmu (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨pf10, hpf10⟩ : ∃ v : ℚ, v = round32 ((9 : ℚ) - pf9) := ⟨_, rfl⟩
  obtain ⟨pe10, hpe10⟩ : ∃ v : ℚ, v = (9 : ℚ) - pe9 := ⟨_, rfl⟩
  have pm10 : |pe10| ≤ (53 : ℚ) := by rw [hpe10]; exact mag_sub pm3 pm9 (by norm_num)
  have pr10 : |pf10 - pe10| ≤ (198657/34359738368 : ℚ) := by rw [hpf10, hpe10]; exact st_sub pr3 pr9 pm3 pm9 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨pf11, hpf11⟩ : ∃ v : ℚ, v = max pf10 pf8 := ⟨_, rfl⟩
  obtain ⟨pe11, hpe11⟩ : ∃ v : ℚ, v = max pe10 pe8 := ⟨_, rfl⟩
  have pm11 : |pe11| ≤ (53 : ℚ) := by rw [hpe11]; exact mag_max pm10 pm8 (by norm_num) (by norm_num)
  have pr11 : |pf11 - pe11| ≤ (9005671/34359738368 : ℚ) := by rw [hpf11, hpe11]; exact err_max pr10 pr8 (by norm_num) (by norm_num)
  obtain ⟨pf12, hpf12⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - pf11) := ⟨_, rfl⟩
  obtain ⟨pe12, hpe12⟩ : ∃ v : ℚ, v = (1 : ℚ) - pe11 := ⟨_, rfl⟩
  have pm12 : |pe12| ≤ (54 : ℚ) := by rw [hpe12]; exact mag_sub pm2 pm11 (by norm_num)
  have pr12 : |pf12 - pe12| ≤ (1139533/4294967296 : ℚ) := by rw [hpf12, hpe12]; exact st_sub pr2 pr11 pm2 pm11 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨pf13, hpf13⟩ : ∃ v : ℚ, v = max 0 pf12 := ⟨_, rfl⟩
  obtain ⟨pe13, hpe13⟩ : ∃ v : ℚ, v = max 0 pe12 := ⟨_, rfl⟩
  have pm13 : |pe13| ≤ (54 : ℚ) := by rw [hpe13, abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) ((le_abs_self _).trans pm12)
  have pr13 : |pf13 - pe13| ≤ (1139533/4294967296 : ℚ) := by rw [hpf13, hpe13]; exact (max0_lipschitz _ _).trans pr12
  have pnn13 : 0 ≤ pe13 := by rw [hpe13]; exact le_max_left _ _
  subst_vars
  exact pr13

/-- The compiled `lbs_strip_pass` is within `(4511/16777216 : ℚ)` (about 2.7e-4) of the exact pass for
every float `a ∈ [0, 1]`, `f0 ∈ [0, 1]`, `μ ∈ [0, 1]` and pass. The returned `pass` is passed
through unchanged. -/
theorem stripPass32_error (a f0 μ pass : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hf0 : 0 ≤ f0)
    (hf1 : f0 ≤ 1) (hμ0 : 0 ≤ μ) :
    |stripPass32 a f0 μ pass - stripC a f0 μ pass (prevQ a f0 μ)| ≤ (4511/16777216 : ℚ) := by
  have hs := strip32_error a f0 ha0 ha1 hf0 hf1
  have hE : (0 : ℚ) ≤ (4511/16777216 : ℚ) := by norm_num
  unfold stripPass32 stripC
  dsimp only
  split_ifs with h1 h2 h3 h4
  · simpa using hE
  · simpa using hE
  · exact hs.trans (by norm_num)
  · exact err_max (prev32_error a f0 μ ha0 ha1 hf0 hf1 hμ0 h4.2) hs (by norm_num) (by norm_num)
  · have hμ : μ ≤ 11/128 := by
      by_contra h; exact h2 ⟨h4, by linarith [not_le.mp h]⟩
    exact err_max (prev32_error a f0 μ ha0 ha1 hf0 hf1 hμ0 hμ)
      (err_min (E := (4511/16777216 : ℚ)) (fade32_error μ hμ0 hμ) hs (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

/-! ### Coat pass (`lbs_coat_skin_through`) -/

theorem prevQ_mem (a f0 μ : ℚ) (hμ : μ ≤ 11/128) : 0 ≤ prevQ a f0 μ ∧ prevQ a f0 μ ≤ 36 := by
  unfold prevQ grazingPass
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have := le_max_left (9 - 512 * μ) (f0 * aUpperQ μ a + (1 - f0) * bCornerQ μ a μ)
  linarith

/-- The cosines where `lbs_coat_skin_through` takes its early branch (`as lb_weights' coat_through`). -/
def coatEarly (ac μ : ℚ) : Prop := μ < 1/16384 ∨ (¬(ac < 5/64 ∧ μ ≤ 11/128) ∧ 1/32 ≤ μ)

instance (ac μ : ℚ) : Decidable (coatEarly ac μ) := by unfold coatEarly; infer_instance

/-- Outside the early cosines the strip pass never returns its `pass` argument. -/
theorem stripPass32_pass_irrel {a f0 μ : ℚ} (h : ¬coatEarly a μ) (p q : ℚ) :
    stripPass32 a f0 μ p = stripPass32 a f0 μ q := by
  unfold coatEarly at h
  rw [not_or] at h
  unfold stripPass32
  rw [if_neg h.1, if_neg h.2, if_neg h.1, if_neg h.2]

theorem stripC_early {a f0 μ pass prev : ℚ} (h : coatEarly a μ) :
    stripC a f0 μ pass prev = pass := by
  unfold coatEarly at h
  unfold stripC
  dsimp only
  rcases h with h | h
  · rw [if_pos h]
  · rw [if_neg (not_lt.mpr (by linarith [h.2])), if_pos h]

theorem stripC_mid_mem {a f0 μ pass : ℚ} (h : ¬coatEarly a μ) (ha0 : 0 ≤ a) (hf0 : 0 ≤ f0)
    (hf1 : f0 ≤ 1) : 0 ≤ stripC a f0 μ pass (prevQ a f0 μ) ∧
      stripC a f0 μ pass (prevQ a f0 μ) ≤ 36 := by
  unfold coatEarly at h
  rw [not_or] at h
  have hs0 : 0 ≤ (1 - f0) * (4 * a / (1 + 4 * a)) :=
    mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
  have hs1 : (1 - f0) * (4 * a / (1 + 4 * a)) ≤ 1 := by
    have hq : 4 * a / (1 + 4 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hq0 : 0 ≤ 4 * a / (1 + 4 * a) := div_nonneg (by linarith) (by linarith)
    nlinarith
  unfold stripC
  dsimp only
  rw [if_neg h.1, if_neg h.2]
  split_ifs with h3 h4
  · exact ⟨hs0, by linarith⟩
  · have hp := prevQ_mem a f0 μ h4.2
    exact ⟨le_max_of_le_left hp.1, max_le hp.2 (by linarith)⟩
  · have hμ : μ ≤ 11/128 := by
      by_contra hc; exact h.2 ⟨h4, by linarith [not_le.mp hc]⟩
    have hp := prevQ_mem a f0 μ hμ
    exact ⟨le_max_of_le_left hp.1, max_le hp.2 ((min_le_right _ _).trans (by linarith))⟩

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_coat_skin_through for one lane: `cw` the clamped
coat weight, `col` the clamped coat colour, `u = lb_albedo_upper(ac, f0c, mu)` (a float in
`[0, 1]`), `ac` and `f0c` the coat's roughness and F0. -/
def coat32 (cw col u ac f0c μ : ℚ) : ℚ :=
  let tint := round32 (1 - round32 (cw * round32 (1 - col)))
  if coatEarly ac μ then round32 (tint * max 0 (round32 (1 - round32 (cw * u))))
  else round32 (tint * round32 (round32 (1 - cw) +
    round32 (cw * stripPass32 ac f0c μ (max 0 (round32 (1 - u))))))

/-- SPEC: EXT-004 skin, the exact coat factor `tint ((1 - w) + w P)` of `coat_strip_budget`, with
`P` the exact strip pass at the coat's own unweighted pass `max 0 (1 - u)`. -/
def coatC (cw col u ac f0c μ : ℚ) : ℚ :=
  (1 - cw * (1 - col)) * ((1 - cw) + cw * stripC ac f0c μ (max 0 (1 - u)) (prevQ ac f0c μ))

theorem coat32_early_error (cw col u : ℚ) (hcw0 : 0 ≤ cw) (hcw1 : cw ≤ 1) (hcol0 : 0 ≤ col)
    (hcol1 : col ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |round32 (round32 (1 - round32 (cw * round32 (1 - col))) *
      max 0 (round32 (1 - round32 (cw * u)))) -
      (1 - cw * (1 - col)) * max 0 (1 - cw * u)| ≤ (53257/68719476736 : ℚ) := by
  have mcw : |cw| ≤ 1 := abs_le.mpr ⟨by linarith, hcw1⟩
  have mcol : |col| ≤ 1 := abs_le.mpr ⟨by linarith, hcol1⟩
  have mu : |u| ≤ 1 := abs_le.mpr ⟨by linarith, hu1⟩
  have cer0 : |cw - cw| ≤ 0 := by simp
  have cer1 : |col - col| ≤ 0 := by simp
  have cer2 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have cem2 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  obtain ⟨cef3, hcef3⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - col) := ⟨_, rfl⟩
  obtain ⟨cee3, hcee3⟩ : ∃ v : ℚ, v = (1 : ℚ) - col := ⟨_, rfl⟩
  have cem3 : |cee3| ≤ (1 : ℚ) := by rw [hcee3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have cer3 : |cef3 - cee3| ≤ (4097/68719476736 : ℚ) := by rw [hcef3, hcee3]; exact st_round (Q := (1 : ℚ)) (by rw [← hcee3]; exact cem3) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cef4, hcef4⟩ : ∃ v : ℚ, v = round32 (cw * cef3) := ⟨_, rfl⟩
  obtain ⟨cee4, hcee4⟩ : ∃ v : ℚ, v = cw * cee3 := ⟨_, rfl⟩
  have cem4 : |cee4| ≤ (1 : ℚ) := by rw [hcee4]; exact mag_mul mcw cem3 (by norm_num)
  have cer4 : |cef4 - cee4| ≤ (4097/34359738368 : ℚ) := by rw [hcef4, hcee4]; exact st_mul cer0 cer3 mcw cem3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cef5, hcef5⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - cef4) := ⟨_, rfl⟩
  obtain ⟨cee5, hcee5⟩ : ∃ v : ℚ, v = (1 : ℚ) - cee4 := ⟨_, rfl⟩
  have cem5 : |cee5| ≤ (1 : ℚ) := by rw [hcee5]; rw [hcee4, hcee3]; exact abs_le.mpr ⟨by nlinarith [mul_nonneg hcw0 hcol0], by nlinarith [mul_nonneg hcw0 (sub_nonneg.2 hcol1)]⟩
  have cer5 : |cef5 - cee5| ≤ (16387/68719476736 : ℚ) := by rw [hcef5, hcee5]; exact st_sub cer2 cer4 cem2 cem4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  have cer6 : |u - u| ≤ 0 := by simp
  obtain ⟨cef7, hcef7⟩ : ∃ v : ℚ, v = round32 (cw * u) := ⟨_, rfl⟩
  obtain ⟨cee7, hcee7⟩ : ∃ v : ℚ, v = cw * u := ⟨_, rfl⟩
  have cem7 : |cee7| ≤ (1 : ℚ) := by rw [hcee7]; exact mag_mul mcw mu (by norm_num)
  have cer7 : |cef7 - cee7| ≤ (4097/68719476736 : ℚ) := by rw [hcef7, hcee7]; exact st_mul cer0 cer6 mcw mu (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cef8, hcef8⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - cef7) := ⟨_, rfl⟩
  obtain ⟨cee8, hcee8⟩ : ∃ v : ℚ, v = (1 : ℚ) - cee7 := ⟨_, rfl⟩
  have cem8 : |cee8| ≤ (2 : ℚ) := by rw [hcee8]; exact mag_sub cem2 cem7 (by norm_num)
  have cer8 : |cef8 - cee8| ≤ (6145/34359738368 : ℚ) := by rw [hcef8, hcee8]; exact st_sub cer2 cer7 cem2 cem7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cef9, hcef9⟩ : ∃ v : ℚ, v = max 0 cef8 := ⟨_, rfl⟩
  obtain ⟨cee9, hcee9⟩ : ∃ v : ℚ, v = max 0 cee8 := ⟨_, rfl⟩
  have cem9 : |cee9| ≤ (2 : ℚ) := by rw [hcee9, abs_of_nonneg (le_max_left _ _)]; exact max_le (by norm_num) ((le_abs_self _).trans cem8)
  have cer9 : |cef9 - cee9| ≤ (6145/34359738368 : ℚ) := by rw [hcef9, hcee9]; exact (max0_lipschitz _ _).trans cer8
  have cenn9 : 0 ≤ cee9 := by rw [hcee9]; exact le_max_left _ _
  obtain ⟨cef10, hcef10⟩ : ∃ v : ℚ, v = round32 (cef5 * cef9) := ⟨_, rfl⟩
  obtain ⟨cee10, hcee10⟩ : ∃ v : ℚ, v = cee5 * cee9 := ⟨_, rfl⟩
  have cem10 : |cee10| ≤ (2 : ℚ) := by rw [hcee10]; exact mag_mul cem5 cem9 (by norm_num)
  have cer10 : |cef10 - cee10| ≤ (53257/68719476736 : ℚ) := by rw [hcef10, hcee10]; exact st_mul cer5 cer9 cem5 cem9 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact cer10

theorem coat32_main_error (cw col u ac f0c μ : ℚ) (hcw0 : 0 ≤ cw) (hcw1 : cw ≤ 1)
    (hcol0 : 0 ≤ col) (hcol1 : col ≤ 1) (hac0 : 0 ≤ ac) (hac1 : ac ≤ 1) (hf0 : 0 ≤ f0c)
    (hf1 : f0c ≤ 1) (hμ0 : 0 ≤ μ) (h : ¬coatEarly ac μ) :
    |round32 (round32 (1 - round32 (cw * round32 (1 - col))) * round32 (round32 (1 - cw) +
      round32 (cw * stripPass32 ac f0c μ (max 0 (1 - u))))) - coatC cw col u ac f0c μ| ≤
      (19538051/68719476736 : ℚ) := by
  have mcw : |cw| ≤ 1 := abs_le.mpr ⟨by linarith, hcw1⟩
  have mcol : |col| ≤ 1 := abs_le.mpr ⟨by linarith, hcol1⟩
  have rP := stripPass32_error ac f0c μ (max 0 (1 - u)) hac0 hac1 hf0 hf1 hμ0
  have hm := stripC_mid_mem (pass := max 0 (1 - u)) h hac0 hf0 hf1
  have mP : |stripC ac f0c μ (max 0 (1 - u)) (prevQ ac f0c μ)| ≤ 36 :=
    abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  unfold coatC
  have cmr0 : |cw - cw| ≤ 0 := by simp
  have cmr1 : |col - col| ≤ 0 := by simp
  have cmr2 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
  have cmm2 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
  obtain ⟨cmf3, hcmf3⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - col) := ⟨_, rfl⟩
  obtain ⟨cme3, hcme3⟩ : ∃ v : ℚ, v = (1 : ℚ) - col := ⟨_, rfl⟩
  have cmm3 : |cme3| ≤ (1 : ℚ) := by rw [hcme3]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have cmr3 : |cmf3 - cme3| ≤ (4097/68719476736 : ℚ) := by rw [hcmf3, hcme3]; exact st_round (Q := (1 : ℚ)) (by rw [← hcme3]; exact cmm3) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cmf4, hcmf4⟩ : ∃ v : ℚ, v = round32 (cw * cmf3) := ⟨_, rfl⟩
  obtain ⟨cme4, hcme4⟩ : ∃ v : ℚ, v = cw * cme3 := ⟨_, rfl⟩
  have cmm4 : |cme4| ≤ (1 : ℚ) := by rw [hcme4]; exact mag_mul mcw cmm3 (by norm_num)
  have cmr4 : |cmf4 - cme4| ≤ (4097/34359738368 : ℚ) := by rw [hcmf4, hcme4]; exact st_mul cmr0 cmr3 mcw cmm3 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cmf5, hcmf5⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - cmf4) := ⟨_, rfl⟩
  obtain ⟨cme5, hcme5⟩ : ∃ v : ℚ, v = (1 : ℚ) - cme4 := ⟨_, rfl⟩
  have cmm5 : |cme5| ≤ (1 : ℚ) := by rw [hcme5]; rw [hcme4, hcme3]; exact abs_le.mpr ⟨by nlinarith [mul_nonneg hcw0 hcol0], by nlinarith [mul_nonneg hcw0 (sub_nonneg.2 hcol1)]⟩
  have cmr5 : |cmf5 - cme5| ≤ (16387/68719476736 : ℚ) := by rw [hcmf5, hcme5]; exact st_sub cmr2 cmr4 cmm2 cmm4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cmf6, hcmf6⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - cw) := ⟨_, rfl⟩
  obtain ⟨cme6, hcme6⟩ : ∃ v : ℚ, v = (1 : ℚ) - cw := ⟨_, rfl⟩
  have cmm6 : |cme6| ≤ (1 : ℚ) := by rw [hcme6]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have cmr6 : |cmf6 - cme6| ≤ (4097/68719476736 : ℚ) := by rw [hcmf6, hcme6]; exact st_round (Q := (1 : ℚ)) (by rw [← hcme6]; exact cmm6) (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cmf7, hcmf7⟩ : ∃ v : ℚ, v = round32 (cw * stripPass32 ac f0c μ (max 0 (1 - u))) := ⟨_, rfl⟩
  obtain ⟨cme7, hcme7⟩ : ∃ v : ℚ, v = cw * stripC ac f0c μ (max 0 (1 - u)) (prevQ ac f0c μ) := ⟨_, rfl⟩
  have cmm7 : |cme7| ≤ (36 : ℚ) := by rw [hcme7]; exact mag_mul mcw mP (by norm_num)
  have cmr7 : |cmf7 - cme7| ≤ (9312257/34359738368 : ℚ) := by rw [hcmf7, hcme7]; exact st_mul cmr0 rP mcw mP (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cmf8, hcmf8⟩ : ∃ v : ℚ, v = round32 (cmf6 + cmf7) := ⟨_, rfl⟩
  obtain ⟨cme8, hcme8⟩ : ∃ v : ℚ, v = cme6 + cme7 := ⟨_, rfl⟩
  have cmm8 : |cme8| ≤ (37 : ℚ) := by rw [hcme8]; exact mag_add cmm6 cmm7 (by norm_num)
  have cmr8 : |cmf8 - cme8| ≤ (18780165/68719476736 : ℚ) := by rw [hcmf8, hcme8]; exact st_add cmr6 cmr7 cmm6 cmm7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  obtain ⟨cmf9, hcmf9⟩ : ∃ v : ℚ, v = round32 (cmf5 * cmf8) := ⟨_, rfl⟩
  obtain ⟨cme9, hcme9⟩ : ∃ v : ℚ, v = cme5 * cme8 := ⟨_, rfl⟩
  have cmm9 : |cme9| ≤ (37 : ℚ) := by rw [hcme9]; exact mag_mul cmm5 cmm8 (by norm_num)
  have cmr9 : |cmf9 - cme9| ≤ (19538051/68719476736 : ℚ) := by rw [hcmf9, hcme9]; exact st_mul cmr5 cmr8 cmm5 cmm8 (by norm_num) (by norm_num [u32q, eta32q, pow2])
  subst_vars
  exact cmr9

/-- The compiled `lbs_coat_skin_through` is within `(19538051/68719476736 : ℚ)` (about 2.8e-4) of the exact coat
factor for every float coat weight, colour, albedo bound `u ∈ [0, 1]`, coat roughness, coat F0 and
cosine. On the early cosines the float evaluates `tint max(0, 1 - cw u)`, which differs from the
exact factor only in rounding order (`1 - cw u = (1 - cw) + cw (1 - u)` for `u ≤ 1`). -/
theorem coat32_error (cw col u ac f0c μ : ℚ) (hcw0 : 0 ≤ cw) (hcw1 : cw ≤ 1)
    (hcol0 : 0 ≤ col) (hcol1 : col ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hac0 : 0 ≤ ac)
    (hac1 : ac ≤ 1) (hf0 : 0 ≤ f0c) (hf1 : f0c ≤ 1) (hμ0 : 0 ≤ μ) :
    |coat32 cw col u ac f0c μ - coatC cw col u ac f0c μ| ≤ (19538051/68719476736 : ℚ) := by
  unfold coat32
  dsimp only
  split_ifs with h
  · have hC : coatC cw col u ac f0c μ = (1 - cw * (1 - col)) * max 0 (1 - cw * u) := by
      unfold coatC
      rw [stripC_early h, max_eq_right (by linarith), max_eq_right (by nlinarith)]
      ring
    rw [hC]
    exact (coat32_early_error cw col u hcw0 hcw1 hcol0 hcol1 hu0 hu1).trans (by norm_num)
  · rw [stripPass32_pass_irrel h _ (max 0 (1 - u))]
    exact (coat32_main_error cw col u ac f0c μ hcw0 hcw1 hcol0 hcol1 hac0 hac1 hf0 hf1 hμ0
      h).trans (by norm_num)

/-! ### Skin interface F0 (`lbs_skin_f0`) -/

/-- SPEC: EXT-004 skin, lightbsdf_spectral.h lbs_skin_f0 with `ns = lb_ior(specular_ior)`,
`nc = lb_ior(coat_ior)` (floats in `[1.05, 3]`), `sw`, `cw` the clamped weights. `lb_f0`
re-clamps `ns`, which leaves it unchanged. -/
def skinF032 (ns nc sw cw : ℚ) : ℚ :=
  let r := round32 (round32 (ns - 1) / round32 (ns + 1))
  let f := round32 (r * r)
  if 0 < cw then
    let r2 := round32 (round32 (nc - ns) / round32 (nc + ns))
    round32 (sw * round32 (round32 (round32 (1 - cw) * f) + round32 (cw * round32 (r2 * r2))))
  else round32 (sw * f)

/-- The compiled interface F0 is within `(225297/68719476736 : ℚ)` (about 3.3e-6) of `skinF0` for indices in
`[1, 3]` and weights in `[0, 1]`, on both branches of the `cw > 0` test. -/
theorem skinF032_error (ns nc sw cw : ℚ) (hns0 : 1 ≤ ns) (hns1 : ns ≤ 3) (hnc0 : 1 ≤ nc)
    (hnc1 : nc ≤ 3) (hsw0 : 0 ≤ sw) (hsw1 : sw ≤ 1) (hcw0 : 0 ≤ cw) (hcw1 : cw ≤ 1) :
    |skinF032 ns nc sw cw - skinF0 ns nc sw cw| ≤ (225297/68719476736 : ℚ) := by
  have mns : |ns| ≤ 3 := abs_le.mpr ⟨by linarith, hns1⟩
  have mnc : |nc| ≤ 3 := abs_le.mpr ⟨by linarith, hnc1⟩
  have msw : |sw| ≤ 1 := abs_le.mpr ⟨by linarith, hsw1⟩
  have mcw : |cw| ≤ 1 := abs_le.mpr ⟨by linarith, hcw1⟩
  unfold skinF032
  dsimp only
  split_ifs with hc
  · rw [show skinF0 ns nc sw cw = (sw * ((((1 : ℚ) - cw) * (((ns - (1 : ℚ)) / (ns + (1 : ℚ))) * ((ns - (1 : ℚ)) / (ns + (1 : ℚ))))) + (cw * (((nc - ns) / (nc + ns)) * ((nc - ns) / (nc + ns)))))) by unfold skinF0; ring]
    refine le_trans ?_ (show (225297/68719476736 : ℚ) ≤ (225297/68719476736 : ℚ) by norm_num)
    have k1r0 : |ns - ns| ≤ 0 := by simp
    have k1r1 : |nc - nc| ≤ 0 := by simp
    have k1r2 : |sw - sw| ≤ 0 := by simp
    have k1r3 : |cw - cw| ≤ 0 := by simp
    have k1r4 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
    have k1m4 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
    obtain ⟨k1f5, hk1f5⟩ : ∃ v : ℚ, v = round32 (ns - (1 : ℚ)) := ⟨_, rfl⟩
    obtain ⟨k1e5, hk1e5⟩ : ∃ v : ℚ, v = ns - (1 : ℚ) := ⟨_, rfl⟩
    have k1m5 : |k1e5| ≤ (4 : ℚ) := by rw [hk1e5]; exact mag_sub mns k1m4 (by norm_num)
    have k1r5 : |k1f5 - k1e5| ≤ (16385/68719476736 : ℚ) := by rw [hk1f5, hk1e5]; exact st_sub k1r0 k1r4 mns k1m4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f6, hk1f6⟩ : ∃ v : ℚ, v = round32 (ns + (1 : ℚ)) := ⟨_, rfl⟩
    obtain ⟨k1e6, hk1e6⟩ : ∃ v : ℚ, v = ns + (1 : ℚ) := ⟨_, rfl⟩
    have k1m6 : |k1e6| ≤ (4 : ℚ) := by rw [hk1e6]; exact mag_add mns k1m4 (by norm_num)
    have k1r6 : |k1f6 - k1e6| ≤ (16385/68719476736 : ℚ) := by rw [hk1f6, hk1e6]; exact st_add k1r0 k1r4 mns k1m4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    have k1lo_k1e6 : (2 : ℚ) ≤ |k1e6| := le_abs.mpr (Or.inl (by rw [hk1e6]; linarith))
    obtain ⟨k1f7, hk1f7⟩ : ∃ v : ℚ, v = round32 (k1f5 / k1f6) := ⟨_, rfl⟩
    obtain ⟨k1e7, hk1e7⟩ : ∃ v : ℚ, v = k1e5 / k1e6 := ⟨_, rfl⟩
    have k1m7 : |k1e7| ≤ (1 : ℚ) := by rw [hk1e7]; exact abs_le.mpr ⟨by rw [le_div_iff₀ (by linarith)]; linarith, by rw [div_le_iff₀ (by linarith)]; linarith⟩
    have k1r7 : |k1f7 - k1e7| ≤ (16385/34359738368 : ℚ) := by rw [hk1f7, hk1e7]; exact st_div k1r5 k1r6 k1m5 k1lo_k1e6 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f8, hk1f8⟩ : ∃ v : ℚ, v = round32 (k1f7 * k1f7) := ⟨_, rfl⟩
    obtain ⟨k1e8, hk1e8⟩ : ∃ v : ℚ, v = k1e7 * k1e7 := ⟨_, rfl⟩
    have k1m8 : |k1e8| ≤ (1 : ℚ) := by rw [hk1e8]; exact mag_mul k1m7 k1m7 (by norm_num)
    have k1r8 : |k1f8 - k1e8| ≤ (69637/68719476736 : ℚ) := by rw [hk1f8, hk1e8]; exact st_mul k1r7 k1r7 k1m7 k1m7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f9, hk1f9⟩ : ∃ v : ℚ, v = round32 (nc - ns) := ⟨_, rfl⟩
    obtain ⟨k1e9, hk1e9⟩ : ∃ v : ℚ, v = nc - ns := ⟨_, rfl⟩
    have k1m9 : |k1e9| ≤ (6 : ℚ) := by rw [hk1e9]; exact mag_sub mnc mns (by norm_num)
    have k1r9 : |k1f9 - k1e9| ≤ (24577/68719476736 : ℚ) := by rw [hk1f9, hk1e9]; exact st_sub k1r1 k1r0 mnc mns (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f10, hk1f10⟩ : ∃ v : ℚ, v = round32 (nc + ns) := ⟨_, rfl⟩
    obtain ⟨k1e10, hk1e10⟩ : ∃ v : ℚ, v = nc + ns := ⟨_, rfl⟩
    have k1m10 : |k1e10| ≤ (6 : ℚ) := by rw [hk1e10]; exact mag_add mnc mns (by norm_num)
    have k1r10 : |k1f10 - k1e10| ≤ (24577/68719476736 : ℚ) := by rw [hk1f10, hk1e10]; exact st_add k1r1 k1r0 mnc mns (by norm_num) (by norm_num [u32q, eta32q, pow2])
    have k1lo_k1e10 : (2 : ℚ) ≤ |k1e10| := le_abs.mpr (Or.inl (by rw [hk1e10]; linarith))
    obtain ⟨k1f11, hk1f11⟩ : ∃ v : ℚ, v = round32 (k1f9 / k1f10) := ⟨_, rfl⟩
    obtain ⟨k1e11, hk1e11⟩ : ∃ v : ℚ, v = k1e9 / k1e10 := ⟨_, rfl⟩
    have k1m11 : |k1e11| ≤ (1 : ℚ) := by rw [hk1e11]; exact abs_le.mpr ⟨by rw [le_div_iff₀ (by linarith)]; linarith, by rw [div_le_iff₀ (by linarith)]; linarith⟩
    have k1r11 : |k1f11 - k1e11| ≤ (61443/68719476736 : ℚ) := by rw [hk1f11, hk1e11]; exact st_div k1r9 k1r10 k1m9 k1lo_k1e10 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f12, hk1f12⟩ : ∃ v : ℚ, v = round32 (k1f11 * k1f11) := ⟨_, rfl⟩
    obtain ⟨k1e12, hk1e12⟩ : ∃ v : ℚ, v = k1e11 * k1e11 := ⟨_, rfl⟩
    have k1m12 : |k1e12| ≤ (1 : ℚ) := by rw [hk1e12]; exact mag_mul k1m11 k1m11 (by norm_num)
    have k1r12 : |k1f12 - k1e12| ≤ (126983/68719476736 : ℚ) := by rw [hk1f12, hk1e12]; exact st_mul k1r11 k1r11 k1m11 k1m11 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f13, hk1f13⟩ : ∃ v : ℚ, v = round32 ((1 : ℚ) - cw) := ⟨_, rfl⟩
    obtain ⟨k1e13, hk1e13⟩ : ∃ v : ℚ, v = (1 : ℚ) - cw := ⟨_, rfl⟩
    have k1m13 : |k1e13| ≤ (1 : ℚ) := by rw [hk1e13]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have k1r13 : |k1f13 - k1e13| ≤ (4097/68719476736 : ℚ) := by rw [hk1f13, hk1e13]; exact st_round (Q := (1 : ℚ)) (by rw [← hk1e13]; exact k1m13) (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f14, hk1f14⟩ : ∃ v : ℚ, v = round32 (k1f13 * k1f8) := ⟨_, rfl⟩
    obtain ⟨k1e14, hk1e14⟩ : ∃ v : ℚ, v = k1e13 * k1e8 := ⟨_, rfl⟩
    have k1m14 : |k1e14| ≤ (1 : ℚ) := by rw [hk1e14]; exact mag_mul k1m13 k1m8 (by norm_num)
    have k1r14 : |k1f14 - k1e14| ≤ (77831/68719476736 : ℚ) := by rw [hk1f14, hk1e14]; exact st_mul k1r13 k1r8 k1m13 k1m8 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f15, hk1f15⟩ : ∃ v : ℚ, v = round32 (cw * k1f12) := ⟨_, rfl⟩
    obtain ⟨k1e15, hk1e15⟩ : ∃ v : ℚ, v = cw * k1e12 := ⟨_, rfl⟩
    have k1m15 : |k1e15| ≤ (1 : ℚ) := by rw [hk1e15]; exact mag_mul mcw k1m12 (by norm_num)
    have k1r15 : |k1f15 - k1e15| ≤ (16385/8589934592 : ℚ) := by rw [hk1f15, hk1e15]; exact st_mul k1r3 k1r12 mcw k1m12 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f16, hk1f16⟩ : ∃ v : ℚ, v = round32 (k1f14 + k1f15) := ⟨_, rfl⟩
    obtain ⟨k1e16, hk1e16⟩ : ∃ v : ℚ, v = k1e14 + k1e15 := ⟨_, rfl⟩
    have k1m16 : |k1e16| ≤ (2 : ℚ) := by rw [hk1e16]; exact mag_add k1m14 k1m15 (by norm_num)
    have k1r16 : |k1f16 - k1e16| ≤ (13569/4294967296 : ℚ) := by rw [hk1f16, hk1e16]; exact st_add k1r14 k1r15 k1m14 k1m15 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k1f17, hk1f17⟩ : ∃ v : ℚ, v = round32 (sw * k1f16) := ⟨_, rfl⟩
    obtain ⟨k1e17, hk1e17⟩ : ∃ v : ℚ, v = sw * k1e16 := ⟨_, rfl⟩
    have k1m17 : |k1e17| ≤ (2 : ℚ) := by rw [hk1e17]; exact mag_mul msw k1m16 (by norm_num)
    have k1r17 : |k1f17 - k1e17| ≤ (225297/68719476736 : ℚ) := by rw [hk1f17, hk1e17]; exact st_mul k1r2 k1r16 msw k1m16 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    subst_vars
    exact k1r17
  · have h0 : cw = 0 := le_antisymm (not_lt.mp hc) hcw0
    rw [show skinF0 ns nc sw cw = (sw * (((ns - (1 : ℚ)) / (ns + (1 : ℚ))) * ((ns - (1 : ℚ)) / (ns + (1 : ℚ))))) by unfold skinF0; rw [h0]; ring]
    refine le_trans ?_ (show (36867/34359738368 : ℚ) ≤ (225297/68719476736 : ℚ) by norm_num)
    have k0r0 : |ns - ns| ≤ 0 := by simp
    have k0r1 : |nc - nc| ≤ 0 := by simp
    have k0r2 : |sw - sw| ≤ 0 := by simp
    have k0r3 : |cw - cw| ≤ 0 := by simp
    have k0r4 : |(1 : ℚ) - (1 : ℚ)| ≤ 0 := by simp
    have k0m4 : |(1 : ℚ)| ≤ (1 : ℚ) := by norm_num
    obtain ⟨k0f5, hk0f5⟩ : ∃ v : ℚ, v = round32 (ns - (1 : ℚ)) := ⟨_, rfl⟩
    obtain ⟨k0e5, hk0e5⟩ : ∃ v : ℚ, v = ns - (1 : ℚ) := ⟨_, rfl⟩
    have k0m5 : |k0e5| ≤ (4 : ℚ) := by rw [hk0e5]; exact mag_sub mns k0m4 (by norm_num)
    have k0r5 : |k0f5 - k0e5| ≤ (16385/68719476736 : ℚ) := by rw [hk0f5, hk0e5]; exact st_sub k0r0 k0r4 mns k0m4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k0f6, hk0f6⟩ : ∃ v : ℚ, v = round32 (ns + (1 : ℚ)) := ⟨_, rfl⟩
    obtain ⟨k0e6, hk0e6⟩ : ∃ v : ℚ, v = ns + (1 : ℚ) := ⟨_, rfl⟩
    have k0m6 : |k0e6| ≤ (4 : ℚ) := by rw [hk0e6]; exact mag_add mns k0m4 (by norm_num)
    have k0r6 : |k0f6 - k0e6| ≤ (16385/68719476736 : ℚ) := by rw [hk0f6, hk0e6]; exact st_add k0r0 k0r4 mns k0m4 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    have k0lo_k0e6 : (2 : ℚ) ≤ |k0e6| := le_abs.mpr (Or.inl (by rw [hk0e6]; linarith))
    obtain ⟨k0f7, hk0f7⟩ : ∃ v : ℚ, v = round32 (k0f5 / k0f6) := ⟨_, rfl⟩
    obtain ⟨k0e7, hk0e7⟩ : ∃ v : ℚ, v = k0e5 / k0e6 := ⟨_, rfl⟩
    have k0m7 : |k0e7| ≤ (1 : ℚ) := by rw [hk0e7]; exact abs_le.mpr ⟨by rw [le_div_iff₀ (by linarith)]; linarith, by rw [div_le_iff₀ (by linarith)]; linarith⟩
    have k0r7 : |k0f7 - k0e7| ≤ (16385/34359738368 : ℚ) := by rw [hk0f7, hk0e7]; exact st_div k0r5 k0r6 k0m5 k0lo_k0e6 (by norm_num) (by norm_num) (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k0f8, hk0f8⟩ : ∃ v : ℚ, v = round32 (k0f7 * k0f7) := ⟨_, rfl⟩
    obtain ⟨k0e8, hk0e8⟩ : ∃ v : ℚ, v = k0e7 * k0e7 := ⟨_, rfl⟩
    have k0m8 : |k0e8| ≤ (1 : ℚ) := by rw [hk0e8]; exact mag_mul k0m7 k0m7 (by norm_num)
    have k0r8 : |k0f8 - k0e8| ≤ (69637/68719476736 : ℚ) := by rw [hk0f8, hk0e8]; exact st_mul k0r7 k0r7 k0m7 k0m7 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    obtain ⟨k0f9, hk0f9⟩ : ∃ v : ℚ, v = round32 (sw * k0f8) := ⟨_, rfl⟩
    obtain ⟨k0e9, hk0e9⟩ : ∃ v : ℚ, v = sw * k0e8 := ⟨_, rfl⟩
    have k0m9 : |k0e9| ≤ (1 : ℚ) := by rw [hk0e9]; exact mag_mul msw k0m8 (by norm_num)
    have k0r9 : |k0f9 - k0e9| ≤ (36867/34359738368 : ℚ) := by rw [hk0f9, hk0e9]; exact st_mul k0r2 k0r8 msw k0m8 (by norm_num) (by norm_num [u32q, eta32q, pow2])
    subst_vars
    exact k0r9

end MtlxSpec.LightBsdfSkinCompiled
