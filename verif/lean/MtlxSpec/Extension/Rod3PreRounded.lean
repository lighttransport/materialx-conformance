import MtlxSpec.Extension.Rod3Rounding

/-!
EXT-SUPPORT: EXT-001 — pre-rounded 3D Rodrigues coordinate with a uniform
error envelope.  The renderer rounds `x,y,z,ax,ay,az` to binary32 before the
dot/cross products and rounds `1 - c` inside the factor.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec
open Real



/-- The renderer's binary32 3D first-coordinate pipeline, modeled with `fl32`. -/
noncomputable def rod3CoordXRPre (ax ay az x y z c s : ℝ) : ℝ :=
  let c' := 1 - fl32 (1 - c)
  rod3CoordXR (fl32 ax) (fl32 ay) (fl32 az) (fl32 x) (fl32 y) (fl32 z) c' s

/-- Product/sum part of the pre-rounded first-coordinate bound. -/
theorem rod3CoordXRPre_product_bound (ax ay az x y z c s : ℝ) :
    |rod3CoordXRPre ax ay az x y z c s -
      (fl32 x * (1 - fl32 (1 - c)) +
        (fl32 ay * fl32 z - fl32 az * fl32 y) * s +
        fl32 ax * (fl32 ax * fl32 x + fl32 ay * fl32 y + fl32 az * fl32 z) *
          fl32 (1 - c))| ≤ rod3EtaK x y z ax ay az c s := by
  have hu0 := u32_pos
  have hu1 : u32 ≤ 1 := by linarith [u32_le]
  let A := rod3A x y z ax ay az c s
  have hA : 1 ≤ A := rod3A_ge_one x y z ax ay az c s
  have hA0 : 0 ≤ A := by linarith
  have hpow1 : A ≤ A ^ 64 := by simpa using rod3A_pow_mono x y z ax ay az c s (by norm_num : 1 ≤ 64)
  have hpow2 : A ^ 2 ≤ A ^ 64 := by simpa using rod3A_pow_mono x y z ax ay az c s (by norm_num : 2 ≤ 64)
  have hpow3 : A ^ 3 ≤ A ^ 64 := by simpa using rod3A_pow_mono x y z ax ay az c s (by norm_num : 3 ≤ 64)
  have hpow4 : A ^ 4 ≤ A ^ 64 := by simpa using rod3A_pow_mono x y z ax ay az c s (by norm_num : 4 ≤ 64)
  have hpow5 : A ^ 5 ≤ A ^ 64 := by simpa using rod3A_pow_mono x y z ax ay az c s (by norm_num : 5 ≤ 64)
  have h1c_le : |1 - c| ≤ 2 * A := by
    have ht : |1 - c| ≤ 1 + |c| := by simpa [sub_eq_add_neg] using abs_add_le (1 : ℝ) (-c)
    have hcA : |c| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ax, abs_nonneg ay, abs_nonneg az, abs_nonneg s]
    linarith only [ht, hcA, hA]
  have hx : |x| ≤ A := by unfold A rod3A; linarith [abs_nonneg y, abs_nonneg z, abs_nonneg ax, abs_nonneg ay, abs_nonneg az, abs_nonneg c, abs_nonneg s]
  have hy : |y| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg z, abs_nonneg ax, abs_nonneg ay, abs_nonneg az, abs_nonneg c, abs_nonneg s]
  have hz : |z| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg ax, abs_nonneg ay, abs_nonneg az, abs_nonneg c, abs_nonneg s]
  have hax : |ax| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ay, abs_nonneg az, abs_nonneg c, abs_nonneg s]
  have hay : |ay| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ax, abs_nonneg az, abs_nonneg c, abs_nonneg s]
  have haz : |az| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ax, abs_nonneg ay, abs_nonneg c, abs_nonneg s]
  have hsA : |s| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ax, abs_nonneg ay, abs_nonneg az, abs_nonneg c]
  let X := fl32 x
  let Y := fl32 y
  let Z := fl32 z
  let AX := fl32 ax
  let AY := fl32 ay
  let AZ := fl32 az
  let c' := 1 - fl32 (1 - c)
  have hX : |X| ≤ 2 * A := by dsimp [X]; exact (fl32_abs_le_two x).trans (by linarith only [hx])
  have hY : |Y| ≤ 2 * A := by dsimp [Y]; exact (fl32_abs_le_two y).trans (by linarith only [hy])
  have hZ : |Z| ≤ 2 * A := by dsimp [Z]; exact (fl32_abs_le_two z).trans (by linarith only [hz])
  have hAX : |AX| ≤ 2 * A := by dsimp [AX]; exact (fl32_abs_le_two ax).trans (by linarith only [hax])
  have hAY : |AY| ≤ 2 * A := by dsimp [AY]; exact (fl32_abs_le_two ay).trans (by linarith only [hay])
  have hAZ : |AZ| ≤ 2 * A := by dsimp [AZ]; exact (fl32_abs_le_two az).trans (by linarith only [haz])
  have hc' : |c'| ≤ 5 * A := by
    have hc1a : |fl32 (1 - c)| ≤ 2 * |1 - c| := fl32_abs_le_two (1 - c)
    dsimp [c']
    calc |1 - fl32 (1 - c)| ≤ 1 + |fl32 (1 - c)| := by simpa [sub_eq_add_neg] using (abs_add_le (1 : ℝ) (-(fl32 (1 - c))))
      _ ≤ 1 + 2 * |1 - c| := by gcongr
      _ ≤ 5 * A := by linarith only [h1c_le, hA]
  have hAXprod : |AX * X| ≤ 4 * A ^ 2 := by
    rw [abs_mul]
    calc |AX| * |X| ≤ (2 * A) * (2 * A) := mul_le_mul hAX hX (abs_nonneg X) (by positivity)
      _ = 4 * A ^ 2 := by ring
  have hAYprod : |AY * Y| ≤ 4 * A ^ 2 := by
    rw [abs_mul]
    calc |AY| * |Y| ≤ (2 * A) * (2 * A) := mul_le_mul hAY hY (abs_nonneg Y) (by positivity)
      _ = 4 * A ^ 2 := by ring
  have hAZprod : |AZ * Z| ≤ 4 * A ^ 2 := by
    rw [abs_mul]
    calc |AZ| * |Z| ≤ (2 * A) * (2 * A) := mul_le_mul hAZ hZ (abs_nonneg Z) (by positivity)
      _ = 4 * A ^ 2 := by ring
  have hdotEpre : |AX * X + AY * Y + AZ * Z| ≤ 12 * A ^ 2 := by
    calc |AX * X + AY * Y + AZ * Z| ≤ |AX * X + AY * Y| + |AZ * Z| := abs_add_le _ _
      _ ≤ (|AX * X| + |AY * Y|) + |AZ * Z| := by gcongr; exact abs_add_le _ _
      _ ≤ 12 * A ^ 2 := by linarith only [hAXprod, hAYprod, hAZprod]
  have hdotPre : |rod3DotR AX AY AZ X Y Z| ≤ 1300 * A ^ 2 := by
    have hd := rod3DotR_error AX AY AZ X Y Z
    have hS : |AX * X| + |AY * Y| + |AZ * Z| ≤ 12 * A ^ 2 := by linarith only [hAXprod, hAYprod, hAZprod]
    have h100a : 100 * u32 * (|AX * X| + |AY * Y| + |AZ * Z|) ≤ 100 * u32 * (12 * A ^ 2) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have h100 : 100 * u32 * (|AX * X| + |AY * Y| + |AZ * Z|) ≤ 1200 * u32 * A ^ 2 := by ring_nf at h100a ⊢; exact h100a
    have hdiffu : |rod3DotR AX AY AZ X Y Z - (AX*X + AY*Y + AZ*Z)| ≤ 1200 * u32 * A ^ 2 := by linarith only [hd, h100]
    have hdiff : |rod3DotR AX AY AZ X Y Z - (AX*X + AY*Y + AZ*Z)| ≤ 1200 * A ^ 2 := by
      have hn : 0 ≤ A ^ 2 := by positivity
      nlinarith only [hdiffu, hu1, hn]
    have htri := abs_add_le (rod3DotR AX AY AZ X Y Z - (AX*X + AY*Y + AZ*Z)) (AX*X + AY*Y + AZ*Z)
    calc |rod3DotR AX AY AZ X Y Z| ≤ |rod3DotR AX AY AZ X Y Z - (AX*X + AY*Y + AZ*Z)| + |AX*X + AY*Y + AZ*Z| := by convert htri using 1 <;> ring_nf
      _ ≤ 1300 * A ^ 2 := by nlinarith only [hdiff, hdotEpre]
  have hAYZ : |AY * Z| ≤ 4 * A ^ 2 := by
    rw [abs_mul]
    calc |AY| * |Z| ≤ (2 * A) * (2 * A) := mul_le_mul hAY hZ (abs_nonneg Z) (by positivity)
      _ = 4 * A ^ 2 := by ring
  have hAZY : |AZ * Y| ≤ 4 * A ^ 2 := by
    rw [abs_mul]
    calc |AZ| * |Y| ≤ (2 * A) * (2 * A) := mul_le_mul hAZ hY (abs_nonneg Y) (by positivity)
      _ = 4 * A ^ 2 := by ring
  have hcrossPre : |rod3CrossXR AY AZ Y Z| ≤ 200 * A ^ 2 := by
    have hcerr := rod3CrossXR_error AY AZ Y Z
    have hsumAZ : |AY * Z| + |AZ * Y| ≤ 8 * A ^ 2 := by linarith only [hAYZ, hAZY]
    have hmula : 16 * u32 * (|AY * Z| + |AZ * Y|) ≤ 16 * u32 * (8 * A ^ 2) :=
      mul_le_mul_of_nonneg_left hsumAZ (by positivity)
    have hmul : 16 * u32 * (|AY * Z| + |AZ * Y|) ≤ 128 * u32 * A ^ 2 := by ring_nf at hmula ⊢; exact hmula
    have hdiffu : |rod3CrossXR AY AZ Y Z - (AY * Z - AZ * Y)| ≤ 128 * u32 * A ^ 2 := by linarith only [hcerr, hmul]
    have hdiff : |rod3CrossXR AY AZ Y Z - (AY * Z - AZ * Y)| ≤ 128 * A ^ 2 := by
      have hn : 0 ≤ A ^ 2 := by positivity
      nlinarith only [hdiffu, hu1, hn]
    have hsub : |AY * Z - AZ * Y| ≤ 8 * A ^ 2 := by
      calc |AY * Z - AZ * Y| = |AY * Z + -(AZ * Y)| := by ring_nf
        _ ≤ |AY * Z| + |-(AZ * Y)| := abs_add_le _ _
        _ = |AY * Z| + |AZ * Y| := by rw [abs_neg]
        _ ≤ 8 * A ^ 2 := by linarith only [hAYZ, hAZY]
    have htri := abs_add_le (rod3CrossXR AY AZ Y Z - (AY * Z - AZ * Y)) (AY * Z - AZ * Y)
    calc |rod3CrossXR AY AZ Y Z| ≤ |rod3CrossXR AY AZ Y Z - (AY * Z - AZ * Y)| + |AY * Z - AZ * Y| := by convert htri using 1 <;> ring_nf
      _ ≤ 200 * A ^ 2 := by nlinarith only [hdiff, hsub]
  have hc1abs : |fl32 (1 - c)| ≤ 4 * A := by
    have := fl32_abs_le_two (1 - c)
    linarith only [this, h1c_le]
  have hfactorPre : |fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))| ≤ 50000 * A ^ 4 := by
    have hp : |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)| ≤ 5200 * A ^ 3 := by
      rw [abs_mul]
      calc |rod3DotR AX AY AZ X Y Z| * |fl32 (1 - c)| ≤ (1300 * A ^ 2) * (4 * A) := mul_le_mul hdotPre hc1abs (abs_nonneg (fl32 (1 - c))) (by positivity)
        _ = 5200 * A ^ 3 := by ring
    have h := fl32_abs_le (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))
    calc |fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))| ≤ (1 + u32) * |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)| := h
      _ ≤ 2 * (5200 * A ^ 3) := by
        exact mul_le_mul (by linarith : 1 + u32 ≤ 2) hp (abs_nonneg _) (by positivity)
      _ ≤ 50000 * A ^ 4 := by
        have h34 : A ^ 3 ≤ A ^ 4 := pow_le_pow_right₀ hA (by norm_num : 3 ≤ 4)
        have h3n : 0 ≤ A ^ 3 := by positivity
        linarith only [h34, h3n]
  have hXc : |X * c'| ≤ 10 * A ^ 2 := by
    rw [abs_mul]
    calc |X| * |c'| ≤ (2 * A) * (5 * A) := mul_le_mul hX hc' (abs_nonneg c') (by positivity)
      _ = 10 * A ^ 2 := by ring
  have hcrosss : |rod3CrossXR AY AZ Y Z * s| ≤ 200 * A ^ 3 := by
    rw [abs_mul]
    calc |rod3CrossXR AY AZ Y Z| * |s| ≤ (200 * A ^ 2) * A := mul_le_mul hcrossPre hsA (abs_nonneg s) (by positivity)
      _ = 200 * A ^ 3 := by ring
  have hAXfactor : |AX * fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))| ≤ 100000 * A ^ 5 := by
    rw [abs_mul]
    calc |AX| * |fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))| ≤ (2 * A) * (50000 * A ^ 4) := mul_le_mul hAX hfactorPre (abs_nonneg (fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c)))) (by positivity)
      _ = 100000 * A ^ 5 := by ring
  have he1 : u32 * |X * c'| ≤ 10 * u32 * A ^ 2 := by
    have := mul_le_mul_of_nonneg_left hXc hu0.le
    linarith only [this]
  have he2 : u32 * |rod3CrossXR AY AZ Y Z * s| + 16 * u32 * (|AY * Z| + |AZ * Y|) * |s| ≤ 328 * u32 * A ^ 3 := by
    have h1 : u32 * |rod3CrossXR AY AZ Y Z * s| ≤ 200 * u32 * A ^ 3 := by
      have := mul_le_mul_of_nonneg_left hcrosss hu0.le
      linarith only [this]
    have hsum : |AY * Z| + |AZ * Y| ≤ 8 * A ^ 2 := by linarith only [hAYZ, hAZY]
    have h2 : u32 * (|AY * Z| + |AZ * Y|) ≤ u32 * (8 * A ^ 2) := mul_le_mul_of_nonneg_left hsum hu0.le
    have h3 : u32 * (8 * A ^ 2) * |s| ≤ u32 * (8 * A ^ 2) * A := mul_le_mul_of_nonneg_left hsA (by positivity)
    have h2' : u32 * |AY * Z| + u32 * |AZ * Y| ≤ u32 * (8 * A ^ 2) := by convert h2 using 1 <;> ring
    have h2s : (u32 * |AY * Z| + u32 * |AZ * Y|) * |s| ≤ (u32 * (8 * A ^ 2)) * |s| :=
      mul_le_mul_of_nonneg_right h2' (abs_nonneg s)
    ring_nf at h1 h2s h3 ⊢
    linarith only [h1, h2s, h3]
  have hdotcr : |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)| ≤ 5200 * A ^ 3 := by
    rw [abs_mul]
    calc |rod3DotR AX AY AZ X Y Z| * |fl32 (1 - c)| ≤ (1300 * A ^ 2) * (4 * A) := mul_le_mul hdotPre hc1abs (abs_nonneg (fl32 (1 - c))) (by positivity)
      _ = 5200 * A ^ 3 := by ring
  have he3 : u32 * |AX * fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))| +
      |AX| * (u32 * |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)| +
        (100 * u32 * (|AX * X| + |AY * Y| + |AZ * Z|)) * |fl32 (1 - c)|)
      ≤ 200000 * u32 * A ^ 5 + 30000 * u32 * A ^ 4 := by
    have h1 : u32 * |AX * fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))| ≤ 100000 * u32 * A ^ 5 := by
      have := mul_le_mul_of_nonneg_left hAXfactor hu0.le
      linarith only [this]
    have h2a : u32 * |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)| ≤ u32 * (5200 * A ^ 3) := mul_le_mul_of_nonneg_left hdotcr hu0.le
    have h2 : |AX| * (u32 * |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)|) ≤ 10400 * u32 * A ^ 4 := by
      calc |AX| * (u32 * |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)|) ≤ (2 * A) * (u32 * (5200 * A ^ 3)) := mul_le_mul hAX h2a (by positivity) (by positivity)
        _ = 10400 * u32 * A ^ 4 := by ring
    have hS : |AX * X| + |AY * Y| + |AZ * Z| ≤ 12 * A ^ 2 := by linarith only [hAXprod, hAYprod, hAZprod]
    have h3 : |AX| * ((100 * u32 * (|AX * X| + |AY * Y| + |AZ * Z|)) * |fl32 (1 - c)|) ≤ 9600 * u32 * A ^ 4 := by
      calc |AX| * ((100 * u32 * (|AX * X| + |AY * Y| + |AZ * Z|)) * |fl32 (1 - c)|) ≤ (2 * A) * ((100 * u32 * (12 * A ^ 2)) * (4 * A)) := by gcongr
        _ = 9600 * u32 * A ^ 4 := by ring
    have hs : |AX| * (u32 * |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)| +
        (100 * u32 * (|AX * X| + |AY * Y| + |AZ * Z|)) * |fl32 (1 - c)|) =
        |AX| * (u32 * |rod3DotR AX AY AZ X Y Z * fl32 (1 - c)|) +
          |AX| * ((100 * u32 * (|AX * X| + |AY * Y| + |AZ * Z|)) * |fl32 (1 - c)|) := by ring
    rw [hs]
    have hA4to5 : A ^ 4 ≤ A ^ 5 := pow_le_pow_right₀ hA (by norm_num : 4 ≤ 5)
    have huA4 : 0 ≤ u32 * A ^ 4 := by positivity
    have huA5 : 0 ≤ u32 * A ^ 5 := by positivity
    ring_nf at h1 h2 h3 ⊢
    linarith only [h1, h2, h3, hA4to5, huA4, huA5]
  have hM : 1000 * (1 + |X * c'| + |rod3CrossXR AY AZ Y Z * s| +
      |AX * fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))|) ≤ 200000000 * A ^ 5 := by
    have hA5 : 1 ≤ A ^ 5 := one_le_pow₀ hA
    have hA2to5 : A ^ 2 ≤ A ^ 5 := by simpa using rod3A_pow_mono x y z ax ay az c s (by norm_num : 2 ≤ 5)
    have hA3to5 : A ^ 3 ≤ A ^ 5 := by simpa using rod3A_pow_mono x y z ax ay az c s (by norm_num : 3 ≤ 5)
    have hn : 0 ≤ A ^ 5 := by positivity
    ring_nf at hXc hcrosss hAXfactor hA2to5 hA3to5 ⊢
    linarith only [hXc, hcrosss, hAXfactor, hA5, hA2to5, hA3to5, hn]
  have hetaPre : rod3CoordXEta AX AY AZ X Y Z c' s ≤ rod3EtaK x y z ax ay az c s := by
    unfold rod3CoordXEta rod3CoordXM rod3CoordXe1 rod3CoordXe2 rod3CoordXe3 rod3FactorR
    have hc1' : 1 - c' = fl32 (1 - c) := by dsimp [c']; ring
    rw [hc1']
    have h16M : 16 * u32 * (1000 * (1 + |X * c'| + |rod3CrossXR AY AZ Y Z * s| +
        |AX * fl32 (rod3DotR AX AY AZ X Y Z * fl32 (1 - c))|)) ≤ 16 * u32 * (200000000 * A ^ 5) :=
      mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 16 * u32)
    have hsum3 := add_le_add (add_le_add (add_le_add h16M he1) he2) he3
    have hKbig : (3200200000 : ℝ) ≤ rod3K / 16 := by norm_num [rod3K]
    have hKsmall : (16000 : ℝ) ≤ rod3K / 16 := by norm_num [rod3K]
    have hK2 : (10 : ℝ) ≤ rod3K / 16 := by norm_num [rod3K]
    have hK3 : (328 : ℝ) ≤ rod3K / 16 := by norm_num [rod3K]
    have hK4 : (30000 : ℝ) ≤ rod3K / 16 := by norm_num [rod3K]
    have htermC : u32 * 16000 ≤ (rod3K / 16) * (u32 * A ^ 64) := by
      have hA64one : 1 ≤ A ^ 64 := one_le_pow₀ hA
      calc u32 * 16000 = 16000 * u32 := by ring
        _ ≤ (rod3K / 16) * u32 := mul_le_mul_of_nonneg_right hKsmall hu0.le
        _ ≤ (rod3K / 16) * (u32 * A ^ 64) := by
          exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_left hA64one hu0.le) (by norm_num [rod3K] : 0 ≤ rod3K / 16)
    have hterm2 : u32 * A ^ 2 * 10 ≤ (rod3K / 16) * (u32 * A ^ 64) := by
      calc u32 * A ^ 2 * 10 = 10 * (u32 * A ^ 2) := by ring
        _ ≤ (rod3K / 16) * (u32 * A ^ 2) := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ ≤ (rod3K / 16) * (u32 * A ^ 64) := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 hu0.le) (by norm_num [rod3K] : 0 ≤ rod3K / 16)
    have hterm3 : u32 * A ^ 3 * 328 ≤ (rod3K / 16) * (u32 * A ^ 64) := by
      calc u32 * A ^ 3 * 328 = 328 * (u32 * A ^ 3) := by ring
        _ ≤ (rod3K / 16) * (u32 * A ^ 3) := mul_le_mul_of_nonneg_right hK3 (by positivity)
        _ ≤ (rod3K / 16) * (u32 * A ^ 64) := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow3 hu0.le) (by norm_num [rod3K] : 0 ≤ rod3K / 16)
    have hterm4 : u32 * A ^ 4 * 30000 ≤ (rod3K / 16) * (u32 * A ^ 64) := by
      calc u32 * A ^ 4 * 30000 = 30000 * (u32 * A ^ 4) := by ring
        _ ≤ (rod3K / 16) * (u32 * A ^ 4) := mul_le_mul_of_nonneg_right hK4 (by positivity)
        _ ≤ (rod3K / 16) * (u32 * A ^ 64) := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow4 hu0.le) (by norm_num [rod3K] : 0 ≤ rod3K / 16)
    have hterm5 : u32 * A ^ 5 * 3200200000 ≤ (rod3K / 16) * (u32 * A ^ 64) := by
      calc u32 * A ^ 5 * 3200200000 = 3200200000 * (u32 * A ^ 5) := by ring
        _ ≤ (rod3K / 16) * (u32 * A ^ 5) := mul_le_mul_of_nonneg_right hKbig (by positivity)
        _ ≤ (rod3K / 16) * (u32 * A ^ 64) := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow5 hu0.le) (by norm_num [rod3K] : 0 ≤ rod3K / 16)
    unfold rod3EtaK
    ring_nf at hsum3 htermC hterm2 hterm3 hterm4 hterm5 ⊢
    nlinarith only [hsum3, htermC, hterm2, hterm3, hterm4, hterm5]
  have hraw := rod3CoordXR_concrete AX AY AZ X Y Z c' s
  unfold rod3CoordXRPre
  dsimp only
  have hc1' : 1 - c' = fl32 (1 - c) := by dsimp [c']; ring
  rw [hc1'] at hraw
  exact hraw.trans hetaPre

/-- Fully instantiated pre-rounded first-coordinate Rodrigues bound.  The
`1 - c` rounding enters as the explicit `2uA` part of `epsPre`. -/
theorem rod3CoordXR_full_pre (θ θ' c s ax ay az x y z δ ε : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε) :
    |rod3CoordXRPre ax ay az x y z c s -
      (rod3 θ (fl32 ax) (fl32 ay) (fl32 az) (fl32 x) (fl32 y) (fl32 z)).1| ≤
      (|fl32 x| + |fl32 ay * fl32 z - fl32 az * fl32 y| +
        |fl32 ax * (fl32 ax * fl32 x + fl32 ay * fl32 y + fl32 az * fl32 z)|) *
          (δ + ε + 2 * u32 * rod3A x y z ax ay az c s) +
        rod3EtaK x y z ax ay az c s := by
  let A := rod3A x y z ax ay az c s
  have hA : 1 ≤ A := rod3A_ge_one x y z ax ay az c s
  have h1c_le : |1 - c| ≤ 2 * A := by
    have ht : |1 - c| ≤ 1 + |c| := by simpa [sub_eq_add_neg] using abs_add_le (1 : ℝ) (-c)
    have hcA : |c| ≤ A := by unfold A rod3A; linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ax, abs_nonneg ay, abs_nonneg az, abs_nonneg s]
    linarith only [ht, hcA, hA]
  have hc'err : |(1 - fl32 (1 - c)) - c| ≤ 2 * u32 * A := by
    have hd : (1 - fl32 (1 - c)) - c = -(fl32 (1 - c) - (1 - c)) := by ring
    rw [hd, abs_neg]
    have h := (fl32_error (1 - c)).trans (mul_le_mul_of_nonneg_left h1c_le u32_pos.le)
    convert h using 1 <;> ring
  have hcPre : |(1 - fl32 (1 - c)) - cos θ'| ≤ ε + 2 * u32 * A := by
    calc |(1 - fl32 (1 - c)) - cos θ'| = |((1 - fl32 (1 - c)) - c) + (c - cos θ')| := by congr 1; ring
      _ ≤ |(1 - fl32 (1 - c)) - c| + |c - cos θ'| := abs_add_le _ _
      _ ≤ 2 * u32 * A + ε := add_le_add hc'err hc
      _ = ε + 2 * u32 * A := by ring
  have hsPre : |s - sin θ'| ≤ ε + 2 * u32 * A := by
    exact hs.trans (by nlinarith [u32_pos, hA])
  have hp0 := rod3CoordXRPre_product_bound ax ay az x y z c s
  have hp : |rod3CoordXRPre ax ay az x y z c s -
      (fl32 x * (1 - fl32 (1 - c)) + (fl32 ay * fl32 z - fl32 az * fl32 y) * s +
        fl32 ax * (fl32 ax * fl32 x + fl32 ay * fl32 y + fl32 az * fl32 z) *
          (1 - (1 - fl32 (1 - c))))| ≤ rod3EtaK x y z ax ay az c s := by
    convert hp0 using 1 <;> ring_nf
  simpa [rod3, A, add_assoc] using
    (trig_lincomb_error θ θ' (1 - fl32 (1 - c)) s (fl32 x)
      (fl32 ay * fl32 z - fl32 az * fl32 y)
      (fl32 ax * (fl32 ax * fl32 x + fl32 ay * fl32 y + fl32 az * fl32 z))
      (rod3CoordXRPre ax ay az x y z c s) δ (ε + 2 * u32 * A)
      (rod3EtaK x y z ax ay az c s) hθ hcPre hsPre hp)

/-- Binary32 pre-rounded second coordinate, obtained by the axis/point
permutation `(ay, az, ax; y, z, x)` of the first-coordinate pipeline. -/
noncomputable def rod3CoordYRPre (ax ay az x y z c s : ℝ) : ℝ :=
  rod3CoordXRPre ay az ax y z x c s

/-- Binary32 pre-rounded third coordinate, permutation `(az, ax, ay; z, x, y)`. -/
noncomputable def rod3CoordZRPre (ax ay az x y z c s : ℝ) : ℝ :=
  rod3CoordXRPre az ax ay z x y c s

/-- Fully instantiated pre-rounded second-coordinate Rodrigues bound. -/
theorem rod3CoordYR_full_pre (θ θ' c s ax ay az x y z δ ε : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε) :
    |rod3CoordYRPre ax ay az x y z c s -
      (rod3 θ (fl32 ax) (fl32 ay) (fl32 az) (fl32 x) (fl32 y) (fl32 z)).2.1| ≤
      (|fl32 y| + |fl32 az * fl32 x - fl32 ax * fl32 z| +
        |fl32 ay * (fl32 ax * fl32 x + fl32 ay * fl32 y + fl32 az * fl32 z)|) *
          (δ + ε + 2 * u32 * rod3A x y z ax ay az c s) +
        rod3EtaK x y z ax ay az c s := by
  have h := rod3CoordXR_full_pre θ θ' c s ay az ax y z x δ ε hθ hc hs
  simpa [rod3CoordYRPre, rod3, rod3A, rod3EtaK, add_assoc, add_comm, add_left_comm] using h

/-- Fully instantiated pre-rounded third-coordinate Rodrigues bound. -/
theorem rod3CoordZR_full_pre (θ θ' c s ax ay az x y z δ ε : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε) :
    |rod3CoordZRPre ax ay az x y z c s -
      (rod3 θ (fl32 ax) (fl32 ay) (fl32 az) (fl32 x) (fl32 y) (fl32 z)).2.2| ≤
      (|fl32 z| + |fl32 ax * fl32 y - fl32 ay * fl32 x| +
        |fl32 az * (fl32 ax * fl32 x + fl32 ay * fl32 y + fl32 az * fl32 z)|) *
          (δ + ε + 2 * u32 * rod3A x y z ax ay az c s) +
        rod3EtaK x y z ax ay az c s := by
  have h := rod3CoordXR_full_pre θ θ' c s az ax ay z x y δ ε hθ hc hs
  simpa [rod3CoordZRPre, rod3, rod3A, rod3EtaK, add_assoc, add_comm, add_left_comm] using h

end MtlxSpec
