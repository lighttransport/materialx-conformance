import MtlxSpec.Extension.LightBsdfRoundedWeight
import MtlxSpec.GgxNormalPower

/-! EXT-SUPPORT: EXT-003 — two-sided binary32 bounds of the dielectric Fresnel term, and
sample weights that stay at most one at any direction words.

Rounding errors of the direction sampler are not bounded here. Energy does not depend on
them: every weight below is at most one for all accepted words. -/
namespace MtlxSpec.LightBsdf
open Binary32 Real MtlxSpec.Certified

/-- `down32` of the nonnegative part. -/
def lowOf (q : ℚ) : ℚ := down32 (max 0 q)

/-- Upward rounding with a representable cap. -/
def highOf (cap q : ℚ) : ℚ := min cap (up32 q)

/-- SPEC: MaterialX.PBRSpec.md L572-590 -/
def ipLow (al ah bl bh : ℚ) : ℚ :=
  let g := max (lowOf (al - bh)) (lowOf (bl - ah))
  let s := highOf 64 (ah + bh)
  if s = 0 then 0 else down32 (down32 (g / s) * down32 (g / s))

/-- SPEC: MaterialX.PBRSpec.md L572-590 -/
def ipHigh (al ah bl bh : ℚ) : ℚ :=
  let d := highOf 64 (max (max 0 (ah - bl)) (bh - al))
  let s := down32 (al + bl)
  if s ≤ d then 1 else highOf 1 (highOf 1 (d / s) * highOf 1 (d / s))

structure Range (lo x hi : ℚ) : Prop where
  lo0 : 0 ≤ lo
  le : lo ≤ x
  ge : x ≤ hi

private theorem lowOf_le (q : ℚ) : lowOf q ≤ max 0 q := down32_le _ (le_max_left _ _)

private theorem le_highOf {cap q : ℚ} (h : q ≤ cap) (h0 : 0 ≤ q) (h1 : q ≤ 1000) :
    q ≤ highOf cap q := le_min h (le_up32 q (by rwa [abs_of_nonneg h0]))

private theorem interface_real {al ah bl bh : ℚ} {a b : ℝ} (al0 : 0 ≤ al) (bl0 : 0 ≤ bl)
    (a1 : (al:ℝ) ≤ a) (a2 : a ≤ ah) (b1 : (bl:ℝ) ≤ b) (b2 : b ≤ bh)
    (ah4 : ah ≤ 4) (bh4 : bh ≤ 4) :
    (ipLow al ah bl bh : ℝ) ≤ interfacePower a b ∧
      interfacePower a b ≤ ipHigh al ah bl bh := by
  have a0 : 0 ≤ a := (by exact_mod_cast al0 : (0:ℝ) ≤ al).trans a1
  have b0 : 0 ≤ b := (by exact_mod_cast bl0 : (0:ℝ) ≤ bl).trans b1
  have alah : al ≤ ah := by exact_mod_cast a1.trans a2
  have blbh : bl ≤ bh := by exact_mod_cast b1.trans b2
  have ah0 : 0 ≤ ah := al0.trans alah
  have bh0 : 0 ≤ bh := bl0.trans blbh
  have ip : interfacePower a b = (|a - b| / (a + b))^2 := by
    unfold interfacePower; rw [div_pow, div_pow, sq_abs]
  have iprange := interfacePower_range a b a0 b0
  constructor
  · unfold ipLow
    dsimp only
    split
    · simpa using iprange.1
    rename_i sne
    have sle := le_highOf (cap := 64) (q := ah + bh) (by linarith) (add_nonneg ah0 bh0)
      (by linarith)
    set s := highOf 64 (ah + bh) with hs
    set g := max (lowOf (al - bh)) (lowOf (bl - ah)) with hg
    have g0 : 0 ≤ g := le_trans (down32_nonneg _) (le_max_left _ _)
    have s0 : 0 < s := lt_of_le_of_ne ((add_nonneg ah0 bh0).trans sle) (Ne.symm sne)
    have gd : (g:ℝ) ≤ |a - b| := by
      have one : (lowOf (al - bh) : ℝ) ≤ |a - b| := by
        have h := (Rat.cast_le (K := ℝ)).mpr (lowOf_le (al - bh))
        push_cast at h
        refine h.trans (max_le (abs_nonneg _) ?_)
        exact le_trans (by linarith) (le_abs_self _)
      have two : (lowOf (bl - ah) : ℝ) ≤ |a - b| := by
        have h := (Rat.cast_le (K := ℝ)).mpr (lowOf_le (bl - ah))
        push_cast at h
        refine h.trans (max_le (abs_nonneg _) ?_)
        exact le_trans (by linarith) (neg_le_abs _)
      rw [hg, Rat.cast_max]; exact max_le one two
    set r := down32 (g / s) with hr
    have r0 : 0 ≤ r := down32_nonneg _
    have rle : r ≤ g / s := down32_le _ (div_nonneg g0 s0.le)
    have low : down32 (r * r) ≤ r * r := down32_le _ (mul_nonneg r0 r0)
    rcases eq_or_lt_of_le (add_nonneg a0 b0) with z | p
    · have : (g:ℝ) ≤ 0 := by
        have ha : a = 0 := by linarith
        have hb : b = 0 := by linarith
        simpa [ha, hb] using gd
      have gz : g = 0 := le_antisymm (by exact_mod_cast this) g0
      have rz : r = 0 := le_antisymm (by simpa [gz] using rle) r0
      have : down32 (r * r) = 0 :=
        le_antisymm (by simpa [rz] using low) (down32_nonneg _)
      rw [this, Rat.cast_zero]; exact iprange.1
    have abs_s : a + b ≤ (s:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr sle
      push_cast at h
      linarith
    have rq : (r:ℝ) ≤ |a - b| / (a + b) := by
      have h := (Rat.cast_le (K := ℝ)).mpr rle
      push_cast at h
      exact h.trans (div_le_div₀ (abs_nonneg _) gd p abs_s)
    have r0' : (0:ℝ) ≤ r := by exact_mod_cast r0
    have h := (Rat.cast_le (K := ℝ)).mpr low
    push_cast at h
    rw [ip, pow_two]
    exact h.trans (mul_le_mul rq rq r0' (r0'.trans rq))
  · unfold ipHigh
    dsimp only
    split
    · simpa using iprange.2
    rename_i sd
    have sd := lt_of_not_ge sd
    set d := highOf 64 (max (max 0 (ah - bl)) (bh - al)) with hd
    set s := down32 (al + bl) with hs
    have dm0 : 0 ≤ max (max 0 (ah - bl)) (bh - al) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have dm := le_highOf (cap := 64) (q := max (max 0 (ah - bl)) (bh - al))
      (max_le (max_le (by norm_num) (by linarith)) (by linarith)) dm0
      (max_le (max_le (by norm_num) (by linarith)) (by linarith))
    have d0 : 0 ≤ d := dm0.trans dm
    have s0 : 0 < s := d0.trans_lt sd
    have sle : s ≤ al + bl := down32_le _ (add_nonneg al0 bl0)
    have ab : (s:ℝ) ≤ a + b := by
      have h := (Rat.cast_le (K := ℝ)).mpr sle
      push_cast at h
      linarith
    have diff : |a - b| ≤ (d:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr dm
      push_cast at h
      refine le_trans (abs_le.mpr ⟨?_, ?_⟩) h
      · have := le_max_right (max (0:ℝ) (ah - bl)) (bh - al)
        linarith
      · have := le_trans (le_max_right (0:ℝ) (ah - bl)) (le_max_left _ ((bh:ℝ) - al))
        linarith
    have q1 : d / s ≤ 1 := (div_le_one s0).mpr sd.le
    have q0 : 0 ≤ d / s := div_nonneg d0 s0.le
    have r := le_highOf (cap := 1) q1 q0 (by linarith)
    set r' := highOf 1 (d / s) with hr
    have r1 : r' ≤ 1 := min_le_left _ _
    have r'0 : 0 ≤ r' := q0.trans r
    have sq := le_highOf (cap := 1) (q := r' * r') (mul_le_one₀ r1 r'0 r1)
      (mul_nonneg r'0 r'0) (by nlinarith)
    have rq : |a - b| / (a + b) ≤ (r':ℝ) := by
      have s0' : (0:ℝ) < s := by exact_mod_cast s0
      have h := (Rat.cast_le (K := ℝ)).mpr r
      push_cast at h
      exact (div_le_div₀ (by exact_mod_cast d0) diff s0' ab).trans h
    have h := (Rat.cast_le (K := ℝ)).mpr sq
    push_cast at h
    rw [ip, pow_two]
    have n : 0 ≤ |a - b| / (a + b) := div_nonneg (abs_nonneg _) (add_nonneg a0 b0)
    exact (mul_le_mul rq rq n (n.trans rq)).trans h

/-! ### Snell root -/

def sinSqHigh (c : ℚ) : ℚ := highOf 1 (1 - down32 (c * c))
def sinSqLow (c : ℚ) : ℚ := lowOf (1 - highOf 1 (c * c))
def snellLow (η c : ℚ) : ℚ := lowOf (1 - highOf 16 (highOf 16 (η * η) * sinSqHigh c))
def snellHigh (η c : ℚ) : ℚ := highOf 1 (max 0 (1 - down32 (down32 (η * η) * sinSqLow c)))
def tLow (η c : ℚ) : ℚ := if snellLow η c = 0 then 0 else rootDown32 (snellLow η c)
def tHigh (η c : ℚ) : ℚ := if snellHigh η c = 0 then 0 else min 1 (rootUp32 (snellHigh η c))

structure FresnelInput (η c : ℚ) : Prop where
  eta_low : 1/4 ≤ η
  eta_high : η ≤ 4
  c0 : 0 ≤ c
  c1 : c ≤ 1

private theorem good_highOf {cap q : ℚ} (hc : Good cap) (h0 : 0 ≤ q) (h1 : q ≤ 1000) :
    Good (highOf cap q) := by
  unfold highOf
  rcases min_choice cap (up32 q) with h | h <;> rw [h]
  · exact hc
  · exact good_up q h0 h1

private theorem good_one : Good 1 := ⟨zero_le_one, by decide +kernel⟩

private theorem snell_bounds {η c : ℚ} (h : FresnelInput η c) :
    (tLow η c : ℝ) ≤ √(1 - (η:ℝ)^2 * (1 - (c:ℝ)^2)) ∧
      √(1 - (η:ℝ)^2 * (1 - (c:ℝ)^2)) ≤ tHigh η c ∧ 0 ≤ tLow η c ∧ tHigh η c ≤ 1 := by
  have η0 : 0 ≤ η := le_trans (by norm_num) h.eta_low
  have cc0 : 0 ≤ c * c := mul_self_nonneg c
  have cc1 : c * c ≤ 1 := mul_le_one₀ h.c1 h.c0 h.c1
  have ee0 : 0 ≤ η * η := mul_self_nonneg η
  have ee16 : η * η ≤ 16 := by nlinarith [h.eta_high]
  have ccl := down32_le (c * c) cc0
  have ccl0 := down32_nonneg (c * c)
  have cch := le_highOf (cap := 1) cc1 cc0 (by linarith)
  have cch1 : highOf 1 (c * c) ≤ 1 := min_le_left _ _
  have x0 : 0 ≤ 1 - down32 (c * c) := by linarith
  have x1 : 1 - down32 (c * c) ≤ 1 := by linarith
  have sh := le_highOf (cap := 1) x1 x0 (by linarith)
  have sh1 : sinSqHigh c ≤ 1 := min_le_left _ _
  have slow : sinSqLow c ≤ 1 - c * c := by
    refine (lowOf_le _).trans (max_le (by linarith) (by linarith))
  have slow0 : 0 ≤ sinSqLow c := down32_nonneg _
  have shigh : 1 - c * c ≤ sinSqHigh c := le_trans (by linarith) sh
  have sh0 : 0 ≤ sinSqHigh c := le_trans (by linarith) shigh
  have eh := le_highOf (cap := 16) ee16 ee0 (by linarith)
  have eh1 : highOf 16 (η * η) ≤ 16 := min_le_left _ _
  have prodh : highOf 16 (η * η) * sinSqHigh c ≤ 16 :=
    (mul_le_mul eh1 sh1 sh0 (by norm_num)).trans_eq (by norm_num)
  have prodh0 : 0 ≤ highOf 16 (η * η) * sinSqHigh c := mul_nonneg (ee0.trans eh) sh0
  have ph := le_highOf (cap := 16) prodh prodh0 (by linarith)
  have el := down32_le (η * η) ee0
  have el0 := down32_nonneg (η * η)
  have pl0 : 0 ≤ down32 (η * η) * sinSqLow c := mul_nonneg el0 slow0
  have pl := down32_le _ pl0
  have pl0' := down32_nonneg (down32 (η * η) * sinSqLow c)
  have ex_low : down32 (down32 (η * η) * sinSqLow c) ≤ η * η * (1 - c * c) :=
    pl.trans (mul_le_mul el slow slow0 ee0)
  have ex_high : η * η * (1 - c * c) ≤ highOf 16 (highOf 16 (η * η) * sinSqHigh c) :=
    (mul_le_mul eh shigh (by linarith) (ee0.trans eh)).trans ph
  have lo : snellLow η c ≤ max 0 (1 - η * η * (1 - c * c)) :=
    (lowOf_le _).trans (max_le_max_left _ (by linarith))
  have m0 : 0 ≤ max 0 (1 - down32 (down32 (η * η) * sinSqLow c)) := le_max_left _ _
  have m1 : max 0 (1 - down32 (down32 (η * η) * sinSqLow c)) ≤ 1 :=
    max_le zero_le_one (by linarith)
  have hi := le_highOf (cap := 1) m1 m0 (by linarith)
  have hi' : max 0 (1 - η * η * (1 - c * c)) ≤ snellHigh η c :=
    (max_le_max_left _ (by linarith : _ ≤ _)).trans hi
  have glo : Good (snellLow η c) := by
    have n : 0 ≤ highOf 16 (highOf 16 (η * η) * sinSqHigh c) := prodh0.trans ph
    exact good_down _ (le_max_left _ _) (max_le (by norm_num) (by linarith))
  have ghi : Good (snellHigh η c) := good_highOf good_one m0 (by linarith)
  have hi1 : snellHigh η c ≤ 1 := min_le_left _ _
  have lo1 : snellLow η c ≤ 1 := by
    refine lo.trans (max_le zero_le_one ?_)
    have : 0 ≤ η * η * (1 - c * c) := mul_nonneg ee0 (by linarith)
    linarith
  have root : √(1 - (η:ℝ)^2 * (1 - (c:ℝ)^2)) =
      √((max 0 (1 - η * η * (1 - c * c)) : ℚ) : ℝ) := by
    push_cast
    rw [pow_two, pow_two]
    rcases le_total (1 - (η:ℝ) * η * (1 - c * c)) 0 with n | n
    · rw [max_eq_left n, sqrt_eq_zero'.mpr n, Real.sqrt_zero]
    · rw [max_eq_right n]
  have loR := (Rat.cast_le (K := ℝ)).mpr lo
  have hiR := (Rat.cast_le (K := ℝ)).mpr hi'
  have root1 : √(1 - (η:ℝ)^2 * (1 - (c:ℝ)^2)) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    have c2 : (c:ℝ)^2 ≤ 1 := by rw [pow_two]; exact_mod_cast cc1
    nlinarith [mul_nonneg (sq_nonneg (η:ℝ)) (sub_nonneg.mpr c2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold tLow
    split
    · rw [Rat.cast_zero]; exact Real.sqrt_nonneg _
    rename_i ne
    have p : 0 < snellLow η c := lt_of_le_of_ne glo.1 (Ne.symm ne)
    refine (rootDown32_le_sqrt _ p (lo1.trans (by norm_num)) glo.2).trans ?_
    rw [root]; exact Real.sqrt_le_sqrt loR
  · unfold tHigh
    split
    · rename_i z
      rw [root, Rat.cast_zero]
      rw [z] at hiR
      exact (sqrt_eq_zero'.mpr (by simpa using hiR)).le
    rename_i ne
    have p : 0 < snellHigh η c := lt_of_le_of_ne ghi.1 (Ne.symm ne)
    rw [Rat.cast_min, Rat.cast_one]
    refine le_min root1 ?_
    refine le_trans ?_ (sqrt_le_rootUp32 _ p (hi1.trans (by norm_num)) ghi.2)
    rw [root]; exact Real.sqrt_le_sqrt hiR
  · unfold tLow
    split
    · exact le_rfl
    · exact down32_nonneg _
  · unfold tHigh
    split
    · exact zero_le_one
    · exact min_le_left _ _

/-! ### Fresnel -/

/-- SPEC: MaterialX.PBRSpec.md L572-590 -/
def fresnelLow (η c : ℚ) : ℚ :=
  let p := ipLow (down32 (η * c)) (highOf 4 (η * c)) (tLow η c) (tHigh η c)
  let q := ipLow c c (down32 (η * tLow η c)) (highOf 4 (η * tHigh η c))
  down32 (down32 (p + q) / 2)

/-- SPEC: MaterialX.PBRSpec.md L572-590 -/
def fresnelHigh (η c : ℚ) : ℚ :=
  let p := ipHigh (down32 (η * c)) (highOf 4 (η * c)) (tLow η c) (tHigh η c)
  let q := ipHigh c c (down32 (η * tLow η c)) (highOf 4 (η * tHigh η c))
  if c = 0 then 1 else highOf 1 (highOf 2 (p + q) / 2)

/-- SPEC: MaterialX.PBRSpec.md L572-590 -/
def transmitLow (η c : ℚ) : ℚ := lowOf (1 - fresnelHigh η c)

private theorem ipLow_nonneg (a b c d : ℚ) : 0 ≤ ipLow a b c d := by
  unfold ipLow
  dsimp only
  split
  · exact le_rfl
  · exact down32_nonneg _

private theorem ipHigh_unit (al ah bl bh : ℚ) (h : 0 ≤ ipHigh al ah bl bh) :
    ipHigh al ah bl bh ≤ 1 := by
  unfold ipHigh
  dsimp only
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem fresnel_bounds {η c : ℚ} (h : FresnelInput η c) :
    (fresnelLow η c : ℝ) ≤ nativeDielectricPowerFresnel η c ∧
      nativeDielectricPowerFresnel η c ≤ fresnelHigh η c := by
  have η0 : 0 ≤ η := le_trans (by norm_num) h.eta_low
  have ηR : (0:ℝ) ≤ η := by exact_mod_cast η0
  have cR : (0:ℝ) ≤ c := by exact_mod_cast h.c0
  obtain ⟨tl, th, tl0, th1⟩ := snell_bounds h
  set t := √(1 - (η:ℝ)^2 * (1 - (c:ℝ)^2)) with ht
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have tl0R : (0:ℝ) ≤ tLow η c := by exact_mod_cast tl0
  have th0 : 0 ≤ tHigh η c := by
    have : (0:ℝ) ≤ tHigh η c := t0.trans th
    exact_mod_cast this
  have ec0 : 0 ≤ η * c := mul_nonneg η0 h.c0
  have ec4 : η * c ≤ 4 := (mul_le_mul h.eta_high h.c1 h.c0 (by norm_num)).trans_eq (by norm_num)
  have et0 : 0 ≤ η * tHigh η c := mul_nonneg η0 th0
  have et4 : η * tHigh η c ≤ 4 :=
    (mul_le_mul h.eta_high th1 th0 (by norm_num)).trans_eq (by norm_num)
  have etl0 : 0 ≤ η * tLow η c := mul_nonneg η0 tl0
  have a1 : (down32 (η * c) : ℝ) ≤ η * c := by exact_mod_cast down32_le _ ec0
  have a2 : (η:ℝ) * c ≤ highOf 4 (η * c) := by
    exact_mod_cast le_highOf (cap := 4) ec4 ec0 (by linarith)
  have b1 : (down32 (η * tLow η c) : ℝ) ≤ η * t := by
    have x : (down32 (η * tLow η c) : ℝ) ≤ η * tLow η c := by exact_mod_cast down32_le _ etl0
    exact x.trans (mul_le_mul_of_nonneg_left tl ηR)
  have b2 : (η:ℝ) * t ≤ highOf 4 (η * tHigh η c) := by
    have x : (η:ℝ) * tHigh η c ≤ highOf 4 (η * tHigh η c) := by
      exact_mod_cast le_highOf (cap := 4) et4 et0 (by linarith)
    exact (mul_le_mul_of_nonneg_left th ηR).trans x
  have P := interface_real (down32_nonneg (η * c)) tl0 a1 a2 tl th (min_le_left _ _)
    (th1.trans (by norm_num))
  have Q := interface_real h.c0 (down32_nonneg _) le_rfl le_rfl b1 b2 (h.c1.trans (by norm_num))
    (min_le_left _ _)
  set G := (interfacePower (η * c) t + interfacePower c (η * t)) / 2 with hG
  have G1 : G ≤ 1 := by
    have x := (interfacePower_range _ _ (mul_nonneg ηR cR) t0).2
    have y := (interfacePower_range _ _ cR (mul_nonneg ηR t0)).2
    rw [hG]; linarith
  -- the exact value is `G`, or one above `G` under total internal reflection
  have F : nativeDielectricPowerFresnel η c =
      if 1 - (η:ℝ)^2 * (1 - (c:ℝ)^2) ≤ 0 then 1 else G := by
    unfold nativeDielectricPowerFresnel; rfl
  constructor
  · have low : (fresnelLow η c : ℝ) ≤ G := by
      unfold fresnelLow
      dsimp only
      set p := ipLow (down32 (η * c)) (highOf 4 (η * c)) (tLow η c) (tHigh η c)
      set q := ipLow c c (down32 (η * tLow η c)) (highOf 4 (η * tHigh η c))
      have pq : 0 ≤ p + q := add_nonneg (ipLow_nonneg _ _ _ _) (ipLow_nonneg _ _ _ _)
      have x := down32_le _ pq
      have y := down32_le (down32 (p + q) / 2) (div_nonneg (down32_nonneg _) (by norm_num))
      have z : down32 (down32 (p + q) / 2) ≤ (p + q) / 2 :=
        y.trans (by linarith)
      have zR := (Rat.cast_le (K := ℝ)).mpr z
      push_cast at zR
      rw [hG]; linarith [P.1, Q.1]
    rw [F]; split
    · exact low.trans G1
    · exact low
  · unfold fresnelHigh
    dsimp only
    split
    · rw [Rat.cast_one]
      exact (nativeDielectricPowerFresnel_range _ _ ηR cR).2
    rename_i cne
    have cpos : (0:ℝ) < c := by exact_mod_cast lt_of_le_of_ne h.c0 (Ne.symm cne)
    set p := ipHigh (down32 (η * c)) (highOf 4 (η * c)) (tLow η c) (tHigh η c)
    set q := ipHigh c c (down32 (η * tLow η c)) (highOf 4 (η * tHigh η c))
    have p0 : (0:ℝ) ≤ p := (interfacePower_range _ _ (mul_nonneg ηR cR) t0).1.trans P.2
    have q0 : (0:ℝ) ≤ q := (interfacePower_range _ _ cR (mul_nonneg ηR t0)).1.trans Q.2
    have p0' : 0 ≤ p := by exact_mod_cast p0
    have q0' : 0 ≤ q := by exact_mod_cast q0
    have p1 : p ≤ 1 := ipHigh_unit _ _ _ _ p0'
    have q1 : q ≤ 1 := ipHigh_unit _ _ _ _ q0'
    have s := le_highOf (cap := 2) (q := p + q) (by linarith) (add_nonneg p0' q0') (by linarith)
    have s2 : highOf 2 (p + q) ≤ 2 := min_le_left _ _
    have m := le_highOf (cap := 1) (q := highOf 2 (p + q) / 2) (by linarith)
      (div_nonneg ((add_nonneg p0' q0').trans s) (by norm_num)) (by linarith)
    have top : (p + q) / 2 ≤ highOf 1 (highOf 2 (p + q) / 2) := le_trans (by linarith) m
    have topR := (Rat.cast_le (K := ℝ)).mpr top
    push_cast at topR
    have Gtop : G ≤ (highOf 1 (highOf 2 (p + q) / 2) : ℝ) := by
      rw [hG]; linarith [P.2, Q.2]
    rw [F]; split
    · rename_i tir
      have tz : t = 0 := by rw [ht]; exact sqrt_eq_zero'.mpr tir
      have ec : (η:ℝ) * c ≠ 0 := by
        have : (0:ℝ) < η := by
          exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 1/4) h.eta_low
        positivity
      have one : G = 1 := by
        rw [hG, tz]
        unfold interfacePower
        rw [mul_zero, sub_zero, add_zero, sub_zero, add_zero, div_self ec,
          div_self cpos.ne']
        norm_num
      rw [← one]; exact Gtop
    · exact Gtop

theorem fresnelLow_below {η c : ℚ} (h : FresnelInput η c) :
    Below (fresnelLow η c) (nativeDielectricPowerFresnel η c) :=
  ⟨down32_nonneg _, (fresnel_bounds h).1⟩

theorem transmitLow_below {η c : ℚ} (h : FresnelInput η c) :
    Below (transmitLow η c) (1 - nativeDielectricPowerFresnel η c) := by
  refine ⟨down32_nonneg _, ?_⟩
  have up := (fresnel_bounds h).2
  have r := (nativeDielectricPowerFresnel_range (η:ℝ) c
    (by exact_mod_cast le_trans (by norm_num) h.eta_low) (by exact_mod_cast h.c0)).2
  have x := (Rat.cast_le (K := ℝ)).mpr (lowOf_le (1 - fresnelHigh η c))
  push_cast at x
  exact x.trans (max_le (by linarith) (by linarith))

/-! ### Sample weights at arbitrary direction words -/

theorem maskDown32_le_one {α vx vy vz lx ly lz : ℚ} (v : SmithInput α vx vy vz)
    (l : SmithInput α lx ly lz) : maskDown32 α vx vy vz lx ly lz ≤ 1 := by
  have b := (maskDown32_below v l).2
  have vz0 : (0:ℝ) < vz := by exact_mod_cast v.z0
  have lz0 : (0:ℝ) < lz := by exact_mod_cast l.z0
  have rv := vz0.trans_le (anisotropicRoot_ge α α vx vy vz vz0.le)
  have rl := anisotropicRoot_ge (α:ℝ) α lx ly lz lz0.le
  have : anisotropicMask α α vx vy vz lx ly lz ≤ 1 := by
    unfold anisotropicMask
    rw [if_neg (not_le.mpr lz0), div_le_one (add_pos (mul_pos vz0 (lz0.trans_le rl))
      (mul_pos lz0 rv))]
    nlinarith [mul_le_mul_of_nonneg_left rl vz0.le]
  exact_mod_cast b.trans this

/-- A glass sample that selects reflection with any probability word `p` and weights each
branch by its rounded mask returns at most one, whatever directions were sampled. -/
theorem glassSample_le_one {α p tint vx vy vz rx ry rz tx ty tz : ℚ}
    (v : SmithInput α vx vy vz) (r : SmithInput α rx ry rz) (t : SmithInput α tx ty tz)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (c0 : 0 ≤ tint) (c1 : tint ≤ 1) :
    0 ≤ p * maskDown32 α vx vy vz rx ry rz +
        (1 - p) * (tint * maskDown32 α vx vy vz tx ty tz) ∧
      p * maskDown32 α vx vy vz rx ry rz +
        (1 - p) * (tint * maskDown32 α vx vy vz tx ty tz) ≤ 1 := by
  have a0 : 0 ≤ maskDown32 α vx vy vz rx ry rz := (maskDown32_below v r).1
  have b0 : 0 ≤ maskDown32 α vx vy vz tx ty tz := (maskDown32_below v t).1
  have a1 := maskDown32_le_one v r
  have b1 := maskDown32_le_one v t
  have b : tint * maskDown32 α vx vy vz tx ty tz ≤ 1 := mul_le_one₀ c1 b0 b1
  have p' : 0 ≤ 1 - p := by linarith
  refine ⟨add_nonneg (mul_nonneg p0 a0) (mul_nonneg p' (mul_nonneg c0 b0)), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left a1 p0, mul_le_mul_of_nonneg_left b p']

end MtlxSpec.LightBsdf
