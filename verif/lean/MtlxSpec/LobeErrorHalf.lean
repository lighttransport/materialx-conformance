import MtlxSpec.LobeErrorFresnel

/-!
SPEC: LightRT `eval_rough_transmission` (bsdf.c): the refraction half vector.

`hraw = wo + wi * (1/η)`, `h² = |hraw|²`, `h = hraw * (1/√h²)`, `nh = N·h`, and `ggx_D`
squares `nh`.  This is the quantity `E` of `LobeErrorGgx.rel_d`: the absolute error of
`nh²`.  Inputs: `wo` and `wi` unit float vectors, `|N_i| ≤ 1`; the domain constant
`m ≤ |hraw|` (for `η = 2/3`, `m = 1/2`; for `η = 3/2`, `m = 1/3`, from `|hraw| ≥ |1 - 1/η|`).
-/

namespace MtlxSpec.LobeError

/-- Relative approximations compose. -/
theorem rel_trans {x y z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hxy : Rel x y a) (hyz : Rel y z b) :
    Rel x z (a + b * (1 + a) + 0) := by
  have hy := rel_abs_le hxy
  unfold Rel at *
  have : |z - x| ≤ |z - y| + |y - x| := by
    calc |z - x| = |(z - y) + (y - x)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left hy hb]

/-- Absolute error of one rounded component `x + y * fl(1/η)` (`|x|, |y| ≤ 1`, `1/η ≤ B`). -/
noncomputable def errComp (u B : ℝ) : ℝ :=
  (2 * u + u ^ 2) * B + u * (1 + B + (2 * u + u ^ 2) * B)

theorem half_component {u η B x y ie p rh : ℝ} (hu : 0 ≤ u) (hη : 0 < η) (hB : 1 / η ≤ B)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hie : Fl u (1 / η) ie) (hp : Fl u (y * ie) p) (hr : Fl u (x + p) rh) :
    |rh - (x + y / η)| ≤ errComp u B := by
  have h1 := hie.abs_sub
  have h2 := hp.abs_sub
  have h3 := hr.abs_sub
  have hBn : 0 ≤ B := le_trans (by positivity) hB
  have hi0 : |1 / η| ≤ B := by rw [abs_of_pos (by positivity)]; exact hB
  have hie_b : |ie| ≤ (1 + u) * B := by
    have : |ie| ≤ |1 / η| + |ie - 1 / η| := by
      calc |ie| = |1 / η + (ie - 1 / η)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [mul_le_mul_of_nonneg_left hi0 hu]
  have hyie : |y * ie| ≤ (1 + u) * B := by
    rw [abs_mul]; linarith only [abs_nonneg ie, abs_nonneg y, mul_le_mul hy hie_b (abs_nonneg _) (by norm_num)]
  have hpy : |p - y / η| ≤ (2 * u + u ^ 2) * B := by
    have e : y * ie - y / η = y * (ie - 1 / η) := by ring
    have h4 : |y * ie - y / η| ≤ u * B := by
      rw [e, abs_mul]
      linarith only [mul_le_mul hy (h1.trans (mul_le_mul_of_nonneg_left hi0 hu)) (abs_nonneg _) (by norm_num),
        abs_nonneg (ie - 1 / η)]
    have : |p - y / η| ≤ |p - y * ie| + |y * ie - y / η| := by
      calc |p - y / η| = |(p - y * ie) + (y * ie - y / η)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_left hyie hu]
  have hxp : |x + p| ≤ 1 + B + (2 * u + u ^ 2) * B := by
    have hpb : |p| ≤ B + (2 * u + u ^ 2) * B := by
      have : |p| ≤ |y / η| + |p - y / η| := by
        calc |p| = |y / η + (p - y / η)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hyd : |y / η| ≤ B := by
        rw [abs_div, abs_of_pos hη, div_le_iff₀ hη]
        calc |y| ≤ 1 := hy
          _ = (1 / η) * η := by field_simp
          _ ≤ B * η := mul_le_mul_of_nonneg_right hB hη.le
      linarith
    calc |x + p| ≤ |x| + |p| := abs_add_le _ _
      _ ≤ _ := by linarith
  have : |rh - (x + y / η)| ≤ |rh - (x + p)| + |p - y / η| := by
    calc |rh - (x + y / η)| = |(rh - (x + p)) + (p - y / η)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  unfold errComp
  nlinarith [mul_le_mul_of_nonneg_left hxp hu]

/-- A rounded sum with absolute-error operands. -/
theorem ab_add_round {u x y xe ye z a b M : ℝ} (hu : 0 ≤ u)
    (hx : |x - xe| ≤ a) (hy : |y - ye| ≤ b) (hM : |xe + ye| ≤ M) (hz : Fl u (x + y) z) :
    |z - (xe + ye)| ≤ (a + b) + u * (M + (a + b)) := by
  have h1 := hz.abs_sub
  have hA : |x + y - (xe + ye)| ≤ a + b := by
    have : x + y - (xe + ye) = (x - xe) + (y - ye) := by ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add hx hy)
  have hB : |x + y| ≤ M + (a + b) := by
    calc |x + y| = |(xe + ye) + (x + y - (xe + ye))| := by ring_nf
      _ ≤ |xe + ye| + |x + y - (xe + ye)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have : |z - (xe + ye)| ≤ |z - (x + y)| + |x + y - (xe + ye)| := by
    calc |z - (xe + ye)| = |(z - (x + y)) + (x + y - (xe + ye))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left hB hu]

/-- Sum of squares: the squares of the rounded components approximate `|r|²`. -/
theorem rel_sumsq {A m r1 r2 r3 q1 q2 q3 : ℝ} (hA : 0 ≤ A) (hm : 0 < m)
    (hm2 : m ^ 2 ≤ r1 ^ 2 + r2 ^ 2 + r3 ^ 2)
    (h1 : |q1 - r1| ≤ A) (h2 : |q2 - r2| ≤ A) (h3 : |q3 - r3| ≤ A) :
    Rel (r1 ^ 2 + r2 ^ 2 + r3 ^ 2) (q1 ^ 2 + q2 ^ 2 + q3 ^ 2)
      (2 * (7 / 4) * A / m + 3 * A ^ 2 / m ^ 2) := by
  set H := r1 ^ 2 + r2 ^ 2 + r3 ^ 2 with hH
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hm2
  obtain ⟨s, hs0, hss⟩ : ∃ s : ℝ, 0 ≤ s ∧ s * s = H := ⟨Real.sqrt H, Real.sqrt_nonneg _, Real.mul_self_sqrt hH0.le⟩
  have hms : m ≤ s := by nlinarith
  have hsum : |r1| + |r2| + |r3| ≤ 7 / 4 * s := by
    have hsq : (|r1| + |r2| + |r3|) ^ 2 ≤ 3 * H := by
      rw [hH]
      linarith only [sq_abs r1, sq_abs r2, sq_abs r3, sq_nonneg (|r1| - |r2|), sq_nonneg (|r1| - |r3|),
        sq_nonneg (|r2| - |r3|)]
    nlinarith [abs_nonneg r1, abs_nonneg r2, abs_nonneg r3]
  have key : ∀ q r : ℝ, |q - r| ≤ A → |q ^ 2 - r ^ 2| ≤ 2 * A * |r| + A ^ 2 := by
    intro q r h
    have : q ^ 2 - r ^ 2 = (q - r) * (q - r) + 2 * r * (q - r) := by ring
    rw [this]
    calc _ ≤ |(q - r) * (q - r)| + |2 * r * (q - r)| := abs_add_le _ _
      _ = |q - r| * |q - r| + 2 * |r| * |q - r| := by rw [abs_mul, abs_mul, abs_mul]; norm_num
      _ ≤ A * A + 2 * |r| * A := by
          apply add_le_add
          · exact mul_le_mul h h (abs_nonneg _) hA
          · exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hk1 := key q1 r1 h1
  have hk2 := key q2 r2 h2
  have hk3 := key q3 r3 h3
  have htot : |(q1 ^ 2 + q2 ^ 2 + q3 ^ 2) - H| ≤ 2 * A * (7 / 4 * s) + 3 * A ^ 2 := by
    have : (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) - H = (q1 ^ 2 - r1 ^ 2) + (q2 ^ 2 - r2 ^ 2) + (q3 ^ 2 - r3 ^ 2) := by
      rw [hH]; ring
    rw [this]
    have := abs_add_le (q1 ^ 2 - r1 ^ 2 + (q2 ^ 2 - r2 ^ 2)) (q3 ^ 2 - r3 ^ 2)
    have := abs_add_le (q1 ^ 2 - r1 ^ 2) (q2 ^ 2 - r2 ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 * A)]
  unfold Rel
  rw [abs_of_pos hH0]
  have hsH : s ≤ H / m := by rw [le_div_iff₀ hm]; nlinarith
  have e1 : 2 * A * (7 / 4 * s) ≤ 2 * (7 / 4) * A / m * H := by
    have e0 : 2 * (7 / 4) * A / m * H = 2 * (7 / 4) * A * H / m := by ring
    rw [e0, le_div_iff₀ hm]
    have hc : 0 ≤ 2 * (7 / 4) * A := by positivity
    nlinarith [mul_nonneg hc hs0, mul_le_mul_of_nonneg_left hms (mul_nonneg hc hs0)]
  have e2 : 3 * A ^ 2 ≤ 3 * A ^ 2 / m ^ 2 * H := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 3 * A ^ 2) (sub_nonneg.mpr hm2)]
  nlinarith

/-- One normalised component `fl(r̂ * (1/ŝ))` against `r / s`, `s = |hraw|`. -/
theorem norm_component {u A m ε r rh s ivh hhat : ℝ} (hu : 0 ≤ u) (hA : |rh - r| ≤ A) (hA0 : 0 ≤ A)
    (hm0 : 0 < m) (hms : m ≤ s) (hr : |r| ≤ s) (hε : 0 ≤ ε) (hiv : Rel (1 / s) ivh ε)
    (hh : Fl u (rh * ivh) hhat) :
    |hhat - r / s| ≤ (A * (1 + ε) / m + ε) + u * (1 + (A * (1 + ε) / m + ε)) := by
  have hs0 : 0 < s := lt_of_lt_of_le hm0 hms
  have h1 := hh.abs_sub
  have hivb := rel_abs_le hiv
  rw [abs_of_pos (by positivity : 0 < 1 / s)] at hivb
  have hivb' : |ivh| ≤ (1 + ε) / m := by
    calc |ivh| ≤ (1 + ε) * (1 / s) := hivb
      _ ≤ (1 + ε) * (1 / m) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact one_div_le_one_div_of_le hm0 hms
      _ = _ := by ring
  have hivd : |ivh - 1 / s| ≤ ε * (1 / s) := by
    have := hiv; unfold Rel at this; rwa [abs_of_pos (by positivity : 0 < 1 / s)] at this
  have hrs : |r| * (1 / s) ≤ 1 := by
    rw [mul_one_div, div_le_one hs0]; exact hr
  have e0 : rh * ivh - r / s = (rh - r) * ivh + r * (ivh - 1 / s) := by field_simp; ring
  have hmain : |rh * ivh - r / s| ≤ A * (1 + ε) / m + ε := by
    rw [e0]
    calc _ ≤ |(rh - r) * ivh| + |r * (ivh - 1 / s)| := abs_add_le _ _
      _ = |rh - r| * |ivh| + |r| * |ivh - 1 / s| := by rw [abs_mul, abs_mul]
      _ ≤ A * ((1 + ε) / m) + |r| * (ε * (1 / s)) := by
          apply add_le_add
          · exact mul_le_mul hA hivb' (abs_nonneg _) hA0
          · exact mul_le_mul_of_nonneg_left hivd (abs_nonneg _)
      _ ≤ A * (1 + ε) / m + ε := by
          have : |r| * (ε * (1 / s)) = ε * (|r| * (1 / s)) := by ring
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_left hrs hε, mul_div_assoc A (1 + ε) m]
  have hq : |r / s| ≤ 1 := by rw [abs_div, abs_of_pos hs0, div_le_one hs0]; exact hr
  have hb : |rh * ivh| ≤ 1 + (A * (1 + ε) / m + ε) := by
    calc |rh * ivh| = |r / s + (rh * ivh - r / s)| := by ring_nf
      _ ≤ |r / s| + |rh * ivh - r / s| := abs_add_le _ _
      _ ≤ _ := by linarith
  have : |hhat - r / s| ≤ |hhat - rh * ivh| + |rh * ivh - r / s| := by
    calc |hhat - r / s| = |(hhat - rh * ivh) + (rh * ivh - r / s)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left hb hu]

/-- `fl(fl(N₁ĥ₁ + N₂ĥ₂) + N₃ĥ₃)` against the exact dot product. -/
theorem dot3_abs {u e N1 N2 N3 h1 h2 h3 g1 g2 g3 p1 p2 p3 s1 s2 : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e)
    (hN1 : |N1| ≤ 1) (hN2 : |N2| ≤ 1) (hN3 : |N3| ≤ 1)
    (hg1 : |g1| ≤ 1) (hg2 : |g2| ≤ 1) (hg3 : |g3| ≤ 1)
    (hh1 : |h1 - g1| ≤ e) (hh2 : |h2 - g2| ≤ e) (hh3 : |h3 - g3| ≤ e)
    (hdot : |N1 * g1 + N2 * g2 + N3 * g3| ≤ 1)
    (hp1 : Fl u (N1 * h1) p1) (hp2 : Fl u (N2 * h2) p2) (hp3 : Fl u (N3 * h3) p3)
    (hs1 : Fl u (p1 + p2) s1) (hs2 : Fl u (s1 + p3) s2) :
    |s2 - (N1 * g1 + N2 * g2 + N3 * g3)| ≤
      ((((e + u * (1 + e)) + (e + u * (1 + e))) + u * (2 + ((e + u * (1 + e)) + (e + u * (1 + e)))))
        + (e + u * (1 + e)))
      + u * (1 + ((((e + u * (1 + e)) + (e + u * (1 + e))) + u * (2 + ((e + u * (1 + e)) +
        (e + u * (1 + e))))) + (e + u * (1 + e)))) := by
  have prod : ∀ N h g p : ℝ, |N| ≤ 1 → |g| ≤ 1 → |h - g| ≤ e → Fl u (N * h) p →
      |p - N * g| ≤ e + u * (1 + e) := by
    intro N h g p hN hg hh hp
    have h1 := hp.abs_sub
    have hb : |h| ≤ 1 + e := by
      calc |h| = |g + (h - g)| := by ring_nf
        _ ≤ |g| + |h - g| := abs_add_le _ _
        _ ≤ _ := by linarith
    have e1 : |N * h - N * g| ≤ e := by
      rw [← mul_sub, abs_mul]; nlinarith [abs_nonneg (h - g), abs_nonneg N]
    have e2 : |N * h| ≤ 1 + e := by
      rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg N]
    have : |p - N * g| ≤ |p - N * h| + |N * h - N * g| := by
      calc |p - N * g| = |(p - N * h) + (N * h - N * g)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_left e2 hu]
  have q1 := prod N1 h1 g1 p1 hN1 hg1 hh1 hp1
  have q2 := prod N2 h2 g2 p2 hN2 hg2 hh2 hp2
  have q3 := prod N3 h3 g3 p3 hN3 hg3 hh3 hp3
  have a1 : |N1 * g1 + N2 * g2| ≤ 2 := by
    calc _ ≤ |N1 * g1| + |N2 * g2| := abs_add_le _ _
      _ ≤ 1 + 1 := by
          rw [abs_mul, abs_mul]; exact add_le_add (by nlinarith [abs_nonneg N1, abs_nonneg g1]) (by nlinarith [abs_nonneg N2, abs_nonneg g2])
      _ = 2 := by norm_num
  have r1 := ab_add_round hu q1 q2 a1 hs1
  have r2 := ab_add_round hu r1 q3 (by linarith [hdot, show N1 * g1 + N2 * g2 + N3 * g3 = N1 * g1 + N2 * g2 + N3 * g3 from rfl] : |N1 * g1 + N2 * g2 + N3 * g3| ≤ 1) hs2
  exact r2

set_option maxHeartbeats 3200000

/-- Constants of the half-vector error chain.  `Ac` is the component error, `m` the lower
bound on `|hraw|`. -/
noncomputable def hE1 (u B m : ℝ) : ℝ :=
  2 * (7 / 4) * errComp u B / m + 3 * errComp u B ^ 2 / m ^ 2
noncomputable def hESum (u : ℝ) : ℝ :=
  let eq := (1 + 0) * (1 + 0) * (1 + u) - 1
  let e12 := max eq eq + u * (1 + max eq eq)
  max e12 eq + u * (1 + max e12 eq)
noncomputable def hEH2 (u B m : ℝ) : ℝ := hE1 u B m + hESum u * (1 + hE1 u B m) + 0
noncomputable def hES (u B m : ℝ) : ℝ := hEH2 u B m + u * (1 + hEH2 u B m)
noncomputable def hEIv (u B m : ℝ) : ℝ :=
  ((1 + 0) * (1 + u) + hES u B m - 1) / (1 - hES u B m) + 0
noncomputable def hEh (u B m : ℝ) : ℝ :=
  (errComp u B * (1 + hEIv u B m) / m + hEIv u B m) +
    u * (1 + (errComp u B * (1 + hEIv u B m) / m + hEIv u B m))
noncomputable def hEdot (u B m : ℝ) : ℝ :=
  ((((hEh u B m + u * (1 + hEh u B m)) + (hEh u B m + u * (1 + hEh u B m))) +
      u * (2 + ((hEh u B m + u * (1 + hEh u B m)) + (hEh u B m + u * (1 + hEh u B m)))))
    + (hEh u B m + u * (1 + hEh u B m)))
  + u * (1 + ((((hEh u B m + u * (1 + hEh u B m)) + (hEh u B m + u * (1 + hEh u B m))) +
      u * (2 + ((hEh u B m + u * (1 + hEh u B m)) + (hEh u B m + u * (1 + hEh u B m)))))
    + (hEh u B m + u * (1 + hEh u B m))))
/-- Absolute error `E` of the rounded `nh²`. -/
noncomputable def hE (u B m : ℝ) : ℝ :=
  hEdot u B m * (2 + hEdot u B m) + u * (1 + hEdot u B m) ^ 2

theorem half_E {u η B m : ℝ} {x1 x2 x3 y1 y2 y3 N1 N2 N3 : ℝ}
    {ie p1 p2 p3 r1 r2 r3 q1 q2 q3 t1 t2 sq iv g1 g2 g3 d1 d2 d3 n1 n2 nh hn : ℝ}
    (hu : 0 ≤ u) (hη : 0 < η) (hB : 1 / η ≤ B) (hm : 0 < m)
    (hx1 : |x1| ≤ 1) (hx2 : |x2| ≤ 1) (hx3 : |x3| ≤ 1)
    (hy1 : |y1| ≤ 1) (hy2 : |y2| ≤ 1) (hy3 : |y3| ≤ 1)
    (hN1 : |N1| ≤ 1) (hN2 : |N2| ≤ 1) (hN3 : |N3| ≤ 1)
    (hm2 : m ^ 2 ≤ (x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)
    (hnh : |N1 * ((x1 + y1 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N2 * ((x2 + y2 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N3 * ((x3 + y3 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2))| ≤ 1)
    (hie : Fl u (1 / η) ie)
    (hp1 : Fl u (y1 * ie) p1) (hp2 : Fl u (y2 * ie) p2) (hp3 : Fl u (y3 * ie) p3)
    (hr1 : Fl u (x1 + p1) r1) (hr2 : Fl u (x2 + p2) r2) (hr3 : Fl u (x3 + p3) r3)
    (hq1 : Fl u (r1 * r1) q1) (hq2 : Fl u (r2 * r2) q2) (hq3 : Fl u (r3 * r3) q3)
    (ht1 : Fl u (q1 + q2) t1) (ht2 : Fl u (t1 + q3) t2)
    (hsq : Fl u (Real.sqrt t2) sq) (hiv : Fl u (1 / sq) iv)
    (hg1 : Fl u (r1 * iv) g1) (hg2 : Fl u (r2 * iv) g2) (hg3 : Fl u (r3 * iv) g3)
    (hd1 : Fl u (N1 * g1) d1) (hd2 : Fl u (N2 * g2) d2) (hd3 : Fl u (N3 * g3) d3)
    (hn1 : Fl u (d1 + d2) n1) (hn2 : Fl u (n1 + d3) nh) (hhn : Fl u (nh * nh) hn)
    (hES1 : hES u B m < 1) :
    |hn - (N1 * ((x1 + y1 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N2 * ((x2 + y2 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N3 * ((x3 + y3 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2))) ^ 2|
      ≤ hE u B m := by
  have hBn : 0 ≤ B := le_trans (by positivity) hB
  have hAc0 : 0 ≤ errComp u B := by unfold errComp; positivity
  -- components
  have c1 := half_component hu hη hB hx1 hy1 hie hp1 hr1
  have c2 := half_component hu hη hB hx2 hy2 hie hp2 hr2
  have c3 := half_component hu hη hB hx3 hy3 hie hp3 hr3
  generalize hR1 : x1 + y1 / η = R1 at *
  generalize hR2 : x2 + y2 / η = R2 at *
  generalize hR3 : x3 + y3 / η = R3 at *
  have hH0 : 0 < R1 ^ 2 + R2 ^ 2 + R3 ^ 2 := lt_of_lt_of_le (by positivity) hm2
  generalize hHd : R1 ^ 2 + R2 ^ 2 + R3 ^ 2 = H at *
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hms : m ≤ Real.sqrt H := Real.le_sqrt_of_sq_le hm2
  have hRle : ∀ R : ℝ, R ^ 2 ≤ H → |R| ≤ Real.sqrt H := fun R h => Real.abs_le_sqrt h
  have hr1 : |R1| ≤ Real.sqrt H := hRle R1 (by rw [← hHd]; nlinarith [sq_nonneg R2, sq_nonneg R3])
  have hr2 : |R2| ≤ Real.sqrt H := hRle R2 (by rw [← hHd]; nlinarith [sq_nonneg R1, sq_nonneg R3])
  have hr3 : |R3| ≤ Real.sqrt H := hRle R3 (by rw [← hHd]; nlinarith [sq_nonneg R1, sq_nonneg R2])
  -- the sum of squares
  have hS := rel_sumsq hAc0 hm (by rw [hHd]; exact hm2) c1 c2 c3
  rw [hHd] at hS
  have hrf : ∀ r : ℝ, Rel r r 0 := fun r => by unfold Rel; simp
  have hqe : 0 ≤ (1 + 0) * (1 + 0) * (1 + u) - 1 := by nlinarith
  have hq1' := rel_mul hu le_rfl le_rfl (hrf r1) (hrf r1) hq1
  have hq2' := rel_mul hu le_rfl le_rfl (hrf r2) (hrf r2) hq2
  have hq3' := rel_mul hu le_rfl le_rfl (hrf r3) (hrf r3) hq3
  have hT1 := rel_add_nonneg hu hqe hqe (mul_self_nonneg r1) (mul_self_nonneg r2) hq1' hq2' ht1
  have hqe2 : 0 ≤ max ((1 + 0) * (1 + 0) * (1 + u) - 1) ((1 + 0) * (1 + 0) * (1 + u) - 1) +
      u * (1 + max ((1 + 0) * (1 + 0) * (1 + u) - 1) ((1 + 0) * (1 + 0) * (1 + u) - 1)) := by
    rw [max_self]; positivity
  have hT2 := rel_add_nonneg hu hqe2 hqe (add_nonneg (mul_self_nonneg r1) (mul_self_nonneg r2))
    (mul_self_nonneg r3) hT1 hq3' ht2
  have hSumNN : 0 ≤ hESum u := by
    unfold hESum; simp only [max_self]
    have : 0 ≤ (1 + 0) * (1 + 0) * (1 + u) - 1 := hqe
    positivity
  have hE1n : 0 ≤ hE1 u B m := by unfold hE1; positivity
  have hS' : Rel H (r1 * r1 + r2 * r2 + r3 * r3) (hE1 u B m) := by
    have e : r1 * r1 + r2 * r2 + r3 * r3 = r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by ring
    rw [e]; unfold hE1; exact hS
  have hH2 := rel_trans hE1n hSumNN hS' hT2
  have hEH2n : 0 ≤ hEH2 u B m := by unfold hEH2; positivity
  have hESn : 0 ≤ hES u B m := by unfold hES; positivity
  have hEH21 : hEH2 u B m ≤ 1 := by unfold hES at hES1; nlinarith [mul_nonneg hu (add_nonneg zero_le_one hEH2n)]
  have hsq' := rel_sqrt hu hEH2n hEH21 hH0.le hH2 hsq
  have hiv' := rel_div hu le_rfl hESn hES1 hsH.ne' (hrf 1) hsq' hiv
  have hIvn : 0 ≤ hEIv u B m := by
    unfold hEIv
    have : 0 ≤ 1 - hES u B m := by linarith
    have : 0 ≤ (1 + 0) * (1 + u) + hES u B m - 1 := by nlinarith
    positivity
  -- normalised components
  have n1 := norm_component hu c1 hAc0 hm hms hr1 hIvn hiv' hg1
  have n2 := norm_component hu c2 hAc0 hm hms hr2 hIvn hiv' hg2
  have n3 := norm_component hu c3 hAc0 hm hms hr3 hIvn hiv' hg3
  have hehn : 0 ≤ hEh u B m := by unfold hEh; positivity
  have hq1b : |R1 / Real.sqrt H| ≤ 1 := by rw [abs_div, abs_of_pos hsH, div_le_one hsH]; exact hr1
  have hq2b : |R2 / Real.sqrt H| ≤ 1 := by rw [abs_div, abs_of_pos hsH, div_le_one hsH]; exact hr2
  have hq3b : |R3 / Real.sqrt H| ≤ 1 := by rw [abs_div, abs_of_pos hsH, div_le_one hsH]; exact hr3
  have hd := dot3_abs hu hehn hN1 hN2 hN3 hq1b hq2b hq3b n1 n2 n3 hnh hd1 hd2 hd3 hn1 hn2
  have hEdn : 0 ≤ hEdot u B m := by unfold hEdot; positivity
  have := abs_square_round hu hEdn hnh hd hhn
  unfold hE; exact this

/-- The float `nh = N·ĥ` itself (before squaring) has absolute error at most `hEdot`. -/
theorem half_nh {u η B m : ℝ} {x1 x2 x3 y1 y2 y3 N1 N2 N3 : ℝ}
    {ie p1 p2 p3 r1 r2 r3 q1 q2 q3 t1 t2 sq iv g1 g2 g3 d1 d2 d3 n1 n2 nh : ℝ}
    (hu : 0 ≤ u) (hη : 0 < η) (hB : 1 / η ≤ B) (hm : 0 < m)
    (hx1 : |x1| ≤ 1) (hx2 : |x2| ≤ 1) (hx3 : |x3| ≤ 1)
    (hy1 : |y1| ≤ 1) (hy2 : |y2| ≤ 1) (hy3 : |y3| ≤ 1)
    (hN1 : |N1| ≤ 1) (hN2 : |N2| ≤ 1) (hN3 : |N3| ≤ 1)
    (hm2 : m ^ 2 ≤ (x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)
    (hnh : |N1 * ((x1 + y1 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N2 * ((x2 + y2 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N3 * ((x3 + y3 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2))| ≤ 1)
    (hie : Fl u (1 / η) ie)
    (hp1 : Fl u (y1 * ie) p1) (hp2 : Fl u (y2 * ie) p2) (hp3 : Fl u (y3 * ie) p3)
    (hr1 : Fl u (x1 + p1) r1) (hr2 : Fl u (x2 + p2) r2) (hr3 : Fl u (x3 + p3) r3)
    (hq1 : Fl u (r1 * r1) q1) (hq2 : Fl u (r2 * r2) q2) (hq3 : Fl u (r3 * r3) q3)
    (ht1 : Fl u (q1 + q2) t1) (ht2 : Fl u (t1 + q3) t2)
    (hsq : Fl u (Real.sqrt t2) sq) (hiv : Fl u (1 / sq) iv)
    (hg1 : Fl u (r1 * iv) g1) (hg2 : Fl u (r2 * iv) g2) (hg3 : Fl u (r3 * iv) g3)
    (hd1 : Fl u (N1 * g1) d1) (hd2 : Fl u (N2 * g2) d2) (hd3 : Fl u (N3 * g3) d3)
    (hn1 : Fl u (d1 + d2) n1) (hn2 : Fl u (n1 + d3) nh)
    (hES1 : hES u B m < 1) :
    |nh - (N1 * ((x1 + y1 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N2 * ((x2 + y2 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)) +
           N3 * ((x3 + y3 / η) / Real.sqrt ((x1 + y1 / η) ^ 2 + (x2 + y2 / η) ^ 2 + (x3 + y3 / η) ^ 2)))|
      ≤ hEdot u B m := by
  have hBn : 0 ≤ B := le_trans (by positivity) hB
  have hAc0 : 0 ≤ errComp u B := by unfold errComp; positivity
  -- components
  have c1 := half_component hu hη hB hx1 hy1 hie hp1 hr1
  have c2 := half_component hu hη hB hx2 hy2 hie hp2 hr2
  have c3 := half_component hu hη hB hx3 hy3 hie hp3 hr3
  generalize hR1 : x1 + y1 / η = R1 at *
  generalize hR2 : x2 + y2 / η = R2 at *
  generalize hR3 : x3 + y3 / η = R3 at *
  have hH0 : 0 < R1 ^ 2 + R2 ^ 2 + R3 ^ 2 := lt_of_lt_of_le (by positivity) hm2
  generalize hHd : R1 ^ 2 + R2 ^ 2 + R3 ^ 2 = H at *
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  have hms : m ≤ Real.sqrt H := Real.le_sqrt_of_sq_le hm2
  have hRle : ∀ R : ℝ, R ^ 2 ≤ H → |R| ≤ Real.sqrt H := fun R h => Real.abs_le_sqrt h
  have hr1 : |R1| ≤ Real.sqrt H := hRle R1 (by rw [← hHd]; nlinarith [sq_nonneg R2, sq_nonneg R3])
  have hr2 : |R2| ≤ Real.sqrt H := hRle R2 (by rw [← hHd]; nlinarith [sq_nonneg R1, sq_nonneg R3])
  have hr3 : |R3| ≤ Real.sqrt H := hRle R3 (by rw [← hHd]; nlinarith [sq_nonneg R1, sq_nonneg R2])
  -- the sum of squares
  have hS := rel_sumsq hAc0 hm (by rw [hHd]; exact hm2) c1 c2 c3
  rw [hHd] at hS
  have hrf : ∀ r : ℝ, Rel r r 0 := fun r => by unfold Rel; simp
  have hqe : 0 ≤ (1 + 0) * (1 + 0) * (1 + u) - 1 := by nlinarith
  have hq1' := rel_mul hu le_rfl le_rfl (hrf r1) (hrf r1) hq1
  have hq2' := rel_mul hu le_rfl le_rfl (hrf r2) (hrf r2) hq2
  have hq3' := rel_mul hu le_rfl le_rfl (hrf r3) (hrf r3) hq3
  have hT1 := rel_add_nonneg hu hqe hqe (mul_self_nonneg r1) (mul_self_nonneg r2) hq1' hq2' ht1
  have hqe2 : 0 ≤ max ((1 + 0) * (1 + 0) * (1 + u) - 1) ((1 + 0) * (1 + 0) * (1 + u) - 1) +
      u * (1 + max ((1 + 0) * (1 + 0) * (1 + u) - 1) ((1 + 0) * (1 + 0) * (1 + u) - 1)) := by
    rw [max_self]; positivity
  have hT2 := rel_add_nonneg hu hqe2 hqe (add_nonneg (mul_self_nonneg r1) (mul_self_nonneg r2))
    (mul_self_nonneg r3) hT1 hq3' ht2
  have hSumNN : 0 ≤ hESum u := by
    unfold hESum; simp only [max_self]
    have : 0 ≤ (1 + 0) * (1 + 0) * (1 + u) - 1 := hqe
    positivity
  have hE1n : 0 ≤ hE1 u B m := by unfold hE1; positivity
  have hS' : Rel H (r1 * r1 + r2 * r2 + r3 * r3) (hE1 u B m) := by
    have e : r1 * r1 + r2 * r2 + r3 * r3 = r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by ring
    rw [e]; unfold hE1; exact hS
  have hH2 := rel_trans hE1n hSumNN hS' hT2
  have hEH2n : 0 ≤ hEH2 u B m := by unfold hEH2; positivity
  have hESn : 0 ≤ hES u B m := by unfold hES; positivity
  have hEH21 : hEH2 u B m ≤ 1 := by unfold hES at hES1; nlinarith [mul_nonneg hu (add_nonneg zero_le_one hEH2n)]
  have hsq' := rel_sqrt hu hEH2n hEH21 hH0.le hH2 hsq
  have hiv' := rel_div hu le_rfl hESn hES1 hsH.ne' (hrf 1) hsq' hiv
  have hIvn : 0 ≤ hEIv u B m := by
    unfold hEIv
    have : 0 ≤ 1 - hES u B m := by linarith
    have : 0 ≤ (1 + 0) * (1 + u) + hES u B m - 1 := by nlinarith
    positivity
  -- normalised components
  have n1 := norm_component hu c1 hAc0 hm hms hr1 hIvn hiv' hg1
  have n2 := norm_component hu c2 hAc0 hm hms hr2 hIvn hiv' hg2
  have n3 := norm_component hu c3 hAc0 hm hms hr3 hIvn hiv' hg3
  have hehn : 0 ≤ hEh u B m := by unfold hEh; positivity
  have hq1b : |R1 / Real.sqrt H| ≤ 1 := by rw [abs_div, abs_of_pos hsH, div_le_one hsH]; exact hr1
  have hq2b : |R2 / Real.sqrt H| ≤ 1 := by rw [abs_div, abs_of_pos hsH, div_le_one hsH]; exact hr2
  have hq3b : |R3 / Real.sqrt H| ≤ 1 := by rw [abs_div, abs_of_pos hsH, div_le_one hsH]; exact hr3
  have hd := dot3_abs hu hehn hN1 hN2 hN3 hq1b hq2b hq3b n1 n2 n3 hnh hd1 hd2 hd3 hn1 hn2
  have hEdn : 0 ≤ hEdot u B m := by unfold hEdot; positivity
  exact hd

end MtlxSpec.LobeError
