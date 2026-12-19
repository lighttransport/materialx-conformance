import MtlxSpec.Extension.LightBsdfSkinFloat

/-!
EXT-SUPPORT: EXT-004 — the errors of `τ` and `v` as `skin.h` computes them (`lbs_skin_tv`).

`skin.h` forms `τ` and `v` from the skin parameters with basic float operations and six factors that
depend on the wavelength `nm` only: baseline, eumelanin and pheomelanin absorption (`powf`), dermal
scattering (`powf`), and the HbO₂ / Hb table interpolations; plus the vessel packaging
`(1 - e^{-x}) / x` (`expm1f`). Those factors were checked **exhaustively**, at every float `nm` in
[380, 780] and every float packaging argument the code can form (LightRT
`examples/mtlxrender/tests/skin_exhaustive.c`, against double references with the decimal
constants): relative errors at most 8.56e-7 (baseline), 7.38e-7, 6.37e-7, 1.24e-7, 1.44e-7, 1.44e-7
and 1.01e-7 (packaging). They enter here as `Rel` hypotheses with a common bound `ε = 8.6e-7`; every
other operation follows the standard rounding model (`Rel _ _ u`, constants carrying `(1+u)² - 1`).

`tau_rel`: the computed `τ` is within relative `1.6e-6` of the exact one. `v_rel`: the computed `v`
within relative `8.1e-6` (so absolute, as `v ≤ 1`). `skin_pipeline_error`: with `skin_float_error`'s
closed form, the whole computed skin albedo is within `5e-5` of the exact model at the exact
parameters. What is assumed: the exhaustive results (a property of the libm build that was checked),
the double references (about 1e-15 relative), and no overflow or underflow.
No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSkinInputs

open MtlxSpec.LightBsdfSkin MtlxSpec.LightBsdfSkinFloat

/-! ### The packaging function -/

/-- The packaging factor of blood in vessels, `(1 - e^{-x}) / x`. -/
noncomputable def pk (x : ℝ) : ℝ := (1 - Real.exp (-x)) / x

/-- `1 - e^{-x}` lies above its chord from 0: for `0 < x ≤ y`, `x (1 - e^{-y}) ≤ y (1 - e^{-x})`. -/
theorem chord {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : x * (1 - Real.exp (-y)) ≤ y * (1 - Real.exp (-x)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have ha : 0 ≤ x / y := by positivity
  have hb : 0 ≤ 1 - x / y := by rw [sub_nonneg, div_le_one hy]; exact hxy
  have h := convexOn_exp.2 (Set.mem_univ (-y)) (Set.mem_univ 0) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have e : x / y * -y = -x := by field_simp
  rw [e] at h
  have : y * Real.exp (-x) ≤ x * Real.exp (-y) + (y - x) := by
    have := mul_le_mul_of_nonneg_left h hy.le
    have e2 : y * (x / y * Real.exp (-y) + (1 - x / y)) = x * Real.exp (-y) + (y - x) := by
      field_simp
    linarith
  nlinarith

theorem pk_pos {x : ℝ} (hx : 0 < x) : 0 < pk x := by
  unfold pk
  have : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith); rwa [Real.exp_zero] at this
  apply div_pos _ hx
  linarith

/-- An error of relative size at most `a < 1` in `x` moves `pk x` by at most `a / (1 - a)` relative. -/
theorem pk_rel {x xh a : ℝ} (hx : 0 < x) (ha1 : a < 1) (h : Rel xh x a) :
    Rel (pk xh) (pk x) (a / (1 - a)) := by
  obtain ⟨α, hα, rfl⟩ := h
  obtain ⟨hl, hu⟩ := abs_le.1 hα
  have ha0 : 0 ≤ a := (abs_nonneg _).trans hα
  have h1a : 0 < 1 + α := by linarith
  have hxh : 0 < x * (1 + α) := by positivity
  have hp := pk_pos hx
  have hph := pk_pos hxh
  refine ⟨pk (x * (1 + α)) / pk x - 1, ?_, by field_simp; ring⟩
  have hd : 0 < 1 - a := by linarith
  -- bounds of the ratio R = pk(x(1+α)) / pk x
  rcases le_total 0 α with hα0 | hα0
  · have hle : x ≤ x * (1 + α) := by nlinarith
    have c := chord hx hle
    -- pk (x(1+α)) ≤ pk x  and  pk (x(1+α)) ≥ pk x / (1 + α)
    have hup : pk (x * (1 + α)) ≤ pk x := by
      unfold pk; rw [div_le_div_iff₀ hxh hx]; nlinarith
    have hlo : pk x ≤ (1 + α) * pk (x * (1 + α)) := by
      unfold pk
      have e : (1 + α) * ((1 - Real.exp (-(x * (1 + α)))) / (x * (1 + α))) =
          (1 - Real.exp (-(x * (1 + α)))) / x := by field_simp
      rw [e, div_le_div_iff_of_pos_right hx]
      have : Real.exp (-(x * (1 + α))) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
      linarith
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hp]
      have : (-(a / (1 - a)) + 1) * pk x ≤ pk x / (1 + α) := by
        rw [le_div_iff₀ h1a]
        have : (-(a / (1 - a)) + 1) * (1 + α) ≤ 1 := by
          rw [show -(a / (1 - a)) + 1 = (1 - 2 * a) / (1 - a) by field_simp; ring, div_mul_eq_mul_div,
            div_le_one hd]
          nlinarith
        nlinarith
      have : pk x / (1 + α) ≤ pk (x * (1 + α)) := by rw [div_le_iff₀ h1a]; linarith
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hp]
      have : 0 ≤ a / (1 - a) := by positivity
      nlinarith
  · have hle : x * (1 + α) ≤ x := by nlinarith
    have c := chord hxh hle
    have hup : pk x ≤ pk (x * (1 + α)) := by
      unfold pk; rw [div_le_div_iff₀ hx hxh]; nlinarith
    have hlo : (1 + α) * pk (x * (1 + α)) ≤ pk x := by
      unfold pk
      have e : (1 + α) * ((1 - Real.exp (-(x * (1 + α)))) / (x * (1 + α))) =
          (1 - Real.exp (-(x * (1 + α)))) / x := by field_simp
      rw [e, div_le_div_iff_of_pos_right hx]
      have : Real.exp (-x) ≤ Real.exp (-(x * (1 + α))) := Real.exp_le_exp.2 (by nlinarith)
      linarith
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hp]
      have : 0 ≤ a / (1 - a) := by positivity
      nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hp]
      -- pk (x(1+α)) ≤ pk x / (1 + α) ≤ pk x (1 + a/(1-a))
      have h2 : pk (x * (1 + α)) ≤ pk x / (1 + α) := by rw [le_div_iff₀ h1a]; linarith
      have h3 : pk x / (1 + α) ≤ (a / (1 - a) + 1) * pk x := by
        rw [div_le_iff₀ h1a]
        have : 1 ≤ (a / (1 - a) + 1) * (1 + α) := by
          rw [show a / (1 - a) + 1 = 1 / (1 - a) by field_simp; ring, one_div_mul_eq_div,
            le_div_iff₀ hd]
          nlinarith
        nlinarith
      linarith

/-- `√` keeps a relative error at most `e ≤ 1`. -/
theorem sqrt_rel {r rh e : ℝ} (hr : 0 ≤ r) (he : e ≤ 1) (h : Rel rh r e) :
    Rel (Real.sqrt rh) (Real.sqrt r) e := by
  obtain ⟨α, hα, rfl⟩ := h
  obtain ⟨hl, hu⟩ := abs_le.1 hα
  have h1 : 0 ≤ 1 + α := by linarith
  refine ⟨Real.sqrt (1 + α) - 1, ?_, by rw [Real.sqrt_mul hr]; ring⟩
  have hs0 := Real.sqrt_nonneg (1 + α)
  have hss : Real.sqrt (1 + α) ^ 2 = 1 + α := Real.sq_sqrt h1
  -- |√(1+α) - 1| (√(1+α) + 1) = |α|
  have key : |Real.sqrt (1 + α) - 1| * (Real.sqrt (1 + α) + 1) = |α| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (1 + α) + 1), ← abs_mul]
    congr 1; nlinarith
  have : |Real.sqrt (1 + α) - 1| ≤ |α| := by
    nlinarith [abs_nonneg (Real.sqrt (1 + α) - 1)]
  exact this.trans hα

/-! ### `τ` -/

/-- The common bound of the exhaustively checked factors. -/
noncomputable def ε : ℝ := 86 / 100000000

/-- **`τ` as computed.** `τ = P (d · 10⁻⁴) (f (e E + (1-e) Ph) + (1-f) B)` from exact inputs `f, e, d`
(floats, `f, e ∈ [0, 1]`, `d ≥ 0`), with the factors `E, Ph, B` within `ε`. -/
theorem tau_rel {P f e d E Ph B Eh Phh Bh q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 τh : ℝ}
    (hP : 0 ≤ P) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hd : 0 ≤ d)
    (hE : 0 ≤ E) (hPh : 0 ≤ Ph) (hB : 0 ≤ B)
    (hEh : Rel Eh E ε) (hPhh : Rel Phh Ph ε) (hBh : Rel Bh B ε)
    (h1 : Rel q1 (e * Eh) u) (h2 : Rel q2 (1 - e) u) (h3 : Rel q3 (q2 * Phh) u)
    (h4 : Rel q4 (q1 + q3) u) (h5 : Rel q5 (f * q4) u) (h6 : Rel q6 (1 - f) u)
    (h7 : Rel q7 (q6 * Bh) u) (h8 : Rel q8 (q5 + q7) u) (h9 : Rel q9 (d * (1 / 10000)) ((1 + u) ^ 2 - 1))
    (h10 : Rel q10 (P * q9) ((1 + u) ^ 2 - 1)) (h11 : Rel τh (q10 * q8) u) :
    Rel τh (P * (d * (1 / 10000)) * (f * (e * E + (1 - e) * Ph) + (1 - f) * B)) (16 / 10000000) := by
  have hu := u_nn
  have Q1 : Rel q1 (e * E) (99 / 100000000) :=
    rel_mono (rel_mul (rel_exact e) hEh h1) (by norm_num [u, ε])
  have Q3 : Rel q3 ((1 - e) * Ph) (99 / 100000000) :=
    rel_mono (rel_mul h2 hPhh h3) (by norm_num [u, ε])
  have Q4 : Rel q4 (e * E + (1 - e) * Ph) (106 / 100000000) :=
    rel_mono (rel_add (by positivity) (mul_nonneg (by linarith) hPh) Q1 Q3 h4) (by norm_num [u])
  have Q5 : Rel q5 (f * (e * E + (1 - e) * Ph)) (112 / 100000000) :=
    rel_mono (rel_mul (rel_exact f) Q4 h5) (by norm_num [u])
  have Q7 : Rel q7 ((1 - f) * B) (112 / 100000000) :=
    rel_mono (rel_mul h6 hBh h7) (by norm_num [u, ε])
  have Q8 : Rel q8 (f * (e * E + (1 - e) * Ph) + (1 - f) * B) (119 / 100000000) :=
    rel_mono (rel_add (by positivity) (mul_nonneg (by linarith) hB) Q5 Q7 h8) (by norm_num [u])
  have Q9 : Rel q9 (d * (1 / 10000)) (13 / 100000000) := rel_mono h9 (by norm_num [u])
  have Q10 : Rel q10 (P * (d * (1 / 10000))) (26 / 100000000) :=
    rel_mono (rel_mul (rel_exact P) Q9 h10) (by norm_num [u])
  exact rel_mono (rel_mul Q10 Q8 h11) (by norm_num [u])

/-! ### `v` -/

/-- **`v` as computed.** Blood `b = s O + (1-s) H` (table values `O, H` within `ε`), packed by
`pk (b c₇)`, dermal absorption `A = f_b b pk(b c₇) + (1 - f_b) c₅ B`, scattering `M` within `ε`,
`v = √(A / (A + M))`; inputs `s, f_b ∈ [0, 1]`, constants `c₅, c₇ ≥ 0`. -/
theorem v_rel {s fb c5 c7 O H B M Oh Hh Bh Mh s1 s2 s3 bl x p bp f1 f2 f3 f4 A D r vh : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hfb0 : 0 ≤ fb) (hfb1 : fb ≤ 1) (hc5 : 0 ≤ c5) (hc7 : 0 < c7)
    (hO : 0 ≤ O) (hH : 0 ≤ H) (hB : 0 ≤ B) (hM : 0 < M) (hb : 0 < s * O + (1 - s) * H)
    (hOh : Rel Oh O ε) (hHh : Rel Hh H ε) (hBh : Rel Bh B ε) (hMh : Rel Mh M ε)
    (g1 : Rel s1 (s * Oh) u) (g2 : Rel s2 (1 - s) u) (g3 : Rel s3 (s2 * Hh) u)
    (g4 : Rel bl (s1 + s3) u) (g5 : Rel x (bl * c7) ((1 + u) ^ 2 - 1))
    (g6 : Rel p (pk x) (101 / 1000000000)) (g7 : Rel bp (bl * p) u) (g8 : Rel f1 (fb * bp) u)
    (g9 : Rel f2 (1 - fb) u) (g10 : Rel f3 (f2 * c5) ((1 + u) ^ 2 - 1)) (g11 : Rel f4 (f3 * Bh) u)
    (g12 : Rel A (f1 + f4) u) (g13 : Rel D (A + Mh) u) (g14 : Rel r (A / D) u)
    (g15 : Rel vh (Real.sqrt r) u) :
    Rel vh (Real.sqrt ((fb * (s * O + (1 - s) * H) * pk ((s * O + (1 - s) * H) * c7) + (1 - fb) * c5 * B) /
      ((fb * (s * O + (1 - s) * H) * pk ((s * O + (1 - s) * H) * c7) + (1 - fb) * c5 * B) + M)))
      (81 / 10000000) := by
  have hu := u_nn
  set b := s * O + (1 - s) * H
  have S1 : Rel s1 (s * O) (99 / 100000000) :=
    rel_mono (rel_mul (rel_exact s) hOh g1) (by norm_num [u, ε])
  have S3 : Rel s3 ((1 - s) * H) (99 / 100000000) :=
    rel_mono (rel_mul g2 hHh g3) (by norm_num [u, ε])
  have BL : Rel bl b (106 / 100000000) :=
    rel_mono (rel_add (by positivity) (mul_nonneg (by linarith) hH) S1 S3 g4) (by norm_num [u])
  have X : Rel x (b * c7) (119 / 100000000) :=
    rel_mono (rel_mul BL (rel_exact c7) g5) (by norm_num [u])
  have hbc : 0 < b * c7 := by positivity
  have PKx : Rel (pk x) (pk (b * c7)) (120 / 100000000) :=
    rel_mono (pk_rel hbc (by norm_num) X) (by norm_num)
  have PK : Rel p (pk (b * c7)) (131 / 100000000) :=
    rel_mono (rel_trans PKx g6) (by norm_num)
  have BP : Rel bp (b * pk (b * c7)) (244 / 100000000) :=
    rel_mono (rel_mul BL PK g7) (by norm_num [u])
  have F1 : Rel f1 (fb * (b * pk (b * c7))) (251 / 100000000) :=
    rel_mono (rel_mul (rel_exact fb) BP g8) (by norm_num [u])
  have F3 : Rel f3 ((1 - fb) * c5) (19 / 100000000) :=
    rel_mono (rel_mul g9 (rel_exact c5) g10) (by norm_num [u])
  have F4 : Rel f4 ((1 - fb) * c5 * B) (251 / 100000000) :=
    rel_mono (rel_mul F3 hBh g11) (by norm_num [u, ε])
  have hpk := (pk_pos hbc).le
  have hA0 : 0 ≤ fb * (b * pk (b * c7)) := by positivity
  have hA1 : 0 ≤ (1 - fb) * c5 * B := by
    have : 0 ≤ 1 - fb := by linarith
    positivity
  have AA : Rel A (fb * (b * pk (b * c7)) + (1 - fb) * c5 * B) (258 / 100000000) :=
    rel_mono (rel_add hA0 hA1 F1 F4 g12) (by norm_num [u])
  set Ax := fb * (b * pk (b * c7)) + (1 - fb) * c5 * B
  have hAx : 0 ≤ Ax := add_nonneg hA0 hA1
  have AA' : Rel A Ax (258 / 100000000) := AA
  have MM : Rel Mh M (258 / 100000000) := rel_mono hMh (by norm_num [ε])
  have DD : Rel D (Ax + M) (265 / 100000000) :=
    rel_mono (rel_add hAx hM.le AA' MM g13) (by norm_num [u])
  have RR : Rel r (Ax / (Ax + M)) (796 / 100000000) :=
    rel_mono (rel_div AA DD (by norm_num) (by positivity) g14) (by norm_num [u])
  have SQ : Rel (Real.sqrt r) (Real.sqrt (Ax / (Ax + M))) (796 / 100000000) :=
    sqrt_rel (by positivity) (by norm_num) RR
  have e : Ax = fb * b * pk (b * c7) + (1 - fb) * c5 * B := by simp only [Ax]; ring
  rw [← e]
  exact rel_mono (rel_trans SQ g15) (by norm_num [u])

/-! ### The whole pipeline -/

/-- **The computed skin albedo is within `5e-5` of the exact model.** `τ̂, v̂` as `tau_rel` and `v_rel` give
them, the closed form evaluated in binary32 as `skin_float_error` bounds it (74 u). The measured largest
difference is 2.6e-7. -/
theorem skin_pipeline_error {τh vh : ℚ} {τ v r : ℝ} (hτ : 0 ≤ τ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hvh0 : 0 ≤ vh) (hvh1 : vh ≤ 1) (hT : Rel (τh : ℝ) τ (16 / 10000000))
    (hV : Rel (vh : ℝ) v (81 / 10000000))
    (hf : |clamp01 r - (albedo fittedCoef τh vh : ℝ)| ≤ 74 * u) :
    |clamp01 r - albedoR fittedCoef τ v| ≤ 5 / 100000 := by
  obtain ⟨α, hα, hτh⟩ := hT
  obtain ⟨β, hβ, hvh⟩ := hV
  have hdv : |(vh : ℝ) - v| ≤ 81 / 10000000 := by
    rw [hvh, show v * (1 + β) - v = v * β by ring, abs_mul, abs_of_nonneg hv0]
    nlinarith [abs_nonneg β]
  have h := skin_total_error fittedCoef fittedCoef_valid hτ (by norm_num) hα hτh hv0 hv1 hvh0 hvh1 hf
  refine h.trans ?_
  have hL : (0 : ℝ) ≤ fittedCoef.R0 * (1 + fittedCoef.K1 + 2 * fittedCoef.K2) + 2 * fittedCoef.B := by
    norm_num [fittedCoef]
  have e1 : ((fittedCoef.R0 : ℚ) : ℝ) * (1 + (fittedCoef.K1 : ℝ) + 2 * fittedCoef.K2) + 2 * fittedCoef.B ≤ 31 / 10 := by
    norm_num [fittedCoef]
  have := mul_le_mul_of_nonneg_left hdv hL
  nlinarith [show (74 : ℝ) * u + (1 / (1 - 16 / 10000000) ^ 6 - 1 / (1 + 16 / 10000000) ^ 6) +
      31 / 10 * (81 / 10000000) ≤ 5 / 100000 by norm_num [u], abs_nonneg ((vh : ℝ) - v)]

/-! ### The GLSL copy (`vk/shaders/skin.glsl`) under Vulkan precision

The GLSL factors were checked at every float input on the Vulkan device (LightRT
`tests/test_skin_glsl_exhaustive_vk.c`, ctest `skin_glsl_exhaustive_vk`; RTX 3070: at most 3.41e-6, packaging
2.8e-7); they enter with `εvk = 4e-6` and `2e-6`. Vulkan's precision rules give the rest: `+`, `-`, `*`
correctly rounded (`u`), division within 2.5 ULP (`5 u` relative), `sqrt` inherited from `1 / inversesqrt`
(2 ULP, then a division: within `10 u`). A fused multiply-add satisfies the same hypotheses (its product
is exact). -/

/-- The bound of the GLSL factors. -/
noncomputable def εvk : ℝ := 4 / 1000000

/-- **`τ` in GLSL**, within `4.7e-6` relative. -/
theorem tau_rel_vk {P f e d E Ph B Eh Phh Bh q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 τh : ℝ}
    (hP : 0 ≤ P) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hd : 0 ≤ d)
    (hE : 0 ≤ E) (hPh : 0 ≤ Ph) (hB : 0 ≤ B)
    (hEh : Rel Eh E εvk) (hPhh : Rel Phh Ph εvk) (hBh : Rel Bh B εvk)
    (h1 : Rel q1 (e * Eh) u) (h2 : Rel q2 (1 - e) u) (h3 : Rel q3 (q2 * Phh) u)
    (h4 : Rel q4 (q1 + q3) u) (h5 : Rel q5 (f * q4) u) (h6 : Rel q6 (1 - f) u)
    (h7 : Rel q7 (q6 * Bh) u) (h8 : Rel q8 (q5 + q7) u) (h9 : Rel q9 (d * (1 / 10000)) ((1 + u) ^ 2 - 1))
    (h10 : Rel q10 (P * q9) ((1 + u) ^ 2 - 1)) (h11 : Rel τh (q10 * q8) u) :
    Rel τh (P * (d * (1 / 10000)) * (f * (e * E + (1 - e) * Ph) + (1 - f) * B)) (47 / 10000000) := by
  have hu := u_nn
  have Q1 : Rel q1 (e * E) (407 / 100000000) :=
    rel_mono (rel_mul (rel_exact e) hEh h1) (by norm_num [u, εvk])
  have Q3 : Rel q3 ((1 - e) * Ph) (413 / 100000000) :=
    rel_mono (rel_mul h2 hPhh h3) (by norm_num [u, εvk])
  have Q4 : Rel q4 (e * E + (1 - e) * Ph) (419 / 100000000) :=
    rel_mono (rel_add (by positivity) (mul_nonneg (by linarith) hPh) (rel_mono Q1 (by norm_num)) Q3 h4)
      (by norm_num [u])
  have Q5 : Rel q5 (f * (e * E + (1 - e) * Ph)) (425 / 100000000) :=
    rel_mono (rel_mul (rel_exact f) Q4 h5) (by norm_num [u])
  have Q7 : Rel q7 ((1 - f) * B) (425 / 100000000) :=
    rel_mono (rel_mul h6 hBh h7) (by norm_num [u, εvk])
  have Q8 : Rel q8 (f * (e * E + (1 - e) * Ph) + (1 - f) * B) (431 / 100000000) :=
    rel_mono (rel_add (by positivity) (mul_nonneg (by linarith) hB) Q5 Q7 h8) (by norm_num [u])
  have Q9 : Rel q9 (d * (1 / 10000)) (13 / 100000000) := rel_mono h9 (by norm_num [u])
  have Q10 : Rel q10 (P * (d * (1 / 10000))) (26 / 100000000) :=
    rel_mono (rel_mul (rel_exact P) Q9 h10) (by norm_num [u])
  exact rel_mono (rel_mul Q10 Q8 h11) (by norm_num [u])

/-- **`v` in GLSL**, within `3.4e-5` relative. -/
theorem v_rel_vk {s fb c5 c7 O H B M Oh Hh Bh Mh s1 s2 s3 bl x p bp f1 f2 f3 f4 A D r vh : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hfb0 : 0 ≤ fb) (hfb1 : fb ≤ 1) (hc5 : 0 ≤ c5) (hc7 : 0 < c7)
    (hO : 0 ≤ O) (hH : 0 ≤ H) (hB : 0 ≤ B) (hM : 0 < M) (hb : 0 < s * O + (1 - s) * H)
    (hOh : Rel Oh O εvk) (hHh : Rel Hh H εvk) (hBh : Rel Bh B εvk) (hMh : Rel Mh M εvk)
    (g1 : Rel s1 (s * Oh) u) (g2 : Rel s2 (1 - s) u) (g3 : Rel s3 (s2 * Hh) u)
    (g4 : Rel bl (s1 + s3) u) (g5 : Rel x (bl * c7) ((1 + u) ^ 2 - 1))
    (g6 : Rel p (pk x) (2 / 1000000)) (g7 : Rel bp (bl * p) u) (g8 : Rel f1 (fb * bp) u)
    (g9 : Rel f2 (1 - fb) u) (g10 : Rel f3 (f2 * c5) ((1 + u) ^ 2 - 1)) (g11 : Rel f4 (f3 * Bh) u)
    (g12 : Rel A (f1 + f4) u) (g13 : Rel D (A + Mh) u) (g14 : Rel r (A / D) (5 * u))
    (g15 : Rel vh (Real.sqrt r) (10 * u)) :
    Rel vh (Real.sqrt ((fb * (s * O + (1 - s) * H) * pk ((s * O + (1 - s) * H) * c7) + (1 - fb) * c5 * B) /
      ((fb * (s * O + (1 - s) * H) * pk ((s * O + (1 - s) * H) * c7) + (1 - fb) * c5 * B) + M)))
      (34 / 1000000) := by
  have hu := u_nn
  set b := s * O + (1 - s) * H
  have S1 : Rel s1 (s * O) (407 / 100000000) :=
    rel_mono (rel_mul (rel_exact s) hOh g1) (by norm_num [u, εvk])
  have S3 : Rel s3 ((1 - s) * H) (413 / 100000000) :=
    rel_mono (rel_mul g2 hHh g3) (by norm_num [u, εvk])
  have BL : Rel bl b (419 / 100000000) :=
    rel_mono (rel_add (by positivity) (mul_nonneg (by linarith) hH) (rel_mono S1 (by norm_num)) S3 g4)
      (by norm_num [u])
  have X : Rel x (b * c7) (431 / 100000000) :=
    rel_mono (rel_mul BL (rel_exact c7) g5) (by norm_num [u])
  have hbc : 0 < b * c7 := by positivity
  have PKx : Rel (pk x) (pk (b * c7)) (432 / 100000000) :=
    rel_mono (pk_rel hbc (by norm_num) X) (by norm_num)
  have PK : Rel p (pk (b * c7)) (633 / 100000000) :=
    rel_mono (rel_trans PKx g6) (by norm_num)
  have BP : Rel bp (b * pk (b * c7)) (1060 / 100000000) :=
    rel_mono (rel_mul BL PK g7) (by norm_num [u])
  have F1 : Rel f1 (fb * (b * pk (b * c7))) (1066 / 100000000) :=
    rel_mono (rel_mul (rel_exact fb) BP g8) (by norm_num [u])
  have F3 : Rel f3 ((1 - fb) * c5) (19 / 100000000) :=
    rel_mono (rel_mul g9 (rel_exact c5) g10) (by norm_num [u])
  have F4 : Rel f4 ((1 - fb) * c5 * B) (425 / 100000000) :=
    rel_mono (rel_mul F3 hBh g11) (by norm_num [u, εvk])
  have hpk := (pk_pos hbc).le
  have hA0 : 0 ≤ fb * (b * pk (b * c7)) := by positivity
  have hA1 : 0 ≤ (1 - fb) * c5 * B := by
    have : 0 ≤ 1 - fb := by linarith
    positivity
  have AA : Rel A (fb * (b * pk (b * c7)) + (1 - fb) * c5 * B) (1072 / 100000000) :=
    rel_mono (rel_add hA0 hA1 F1 (rel_mono F4 (by norm_num)) g12) (by norm_num [u])
  set Ax := fb * (b * pk (b * c7)) + (1 - fb) * c5 * B
  have hAx : 0 ≤ Ax := add_nonneg hA0 hA1
  have AA' : Rel A Ax (1072 / 100000000) := AA
  have MM : Rel Mh M (1072 / 100000000) := rel_mono hMh (by norm_num [εvk])
  have DD : Rel D (Ax + M) (1079 / 100000000) :=
    rel_mono (rel_add hAx hM.le AA' MM g13) (by norm_num [u])
  have RR : Rel r (Ax / (Ax + M)) (3270 / 100000000) :=
    rel_mono (rel_div AA DD (by norm_num) (by positivity) g14) (by norm_num [u])
  have SQ : Rel (Real.sqrt r) (Real.sqrt (Ax / (Ax + M))) (3270 / 100000000) :=
    sqrt_rel (by positivity) (by norm_num) RR
  have e : Ax = fb * b * pk (b * c7) + (1 - fb) * c5 * B := by simp only [Ax]; ring
  rw [← e]
  exact rel_mono (rel_trans SQ g15) (by norm_num [u])

/-- **The GLSL skin albedo is within `2e-4` of the exact model**: `τ̂, v̂` as `tau_rel_vk` and `v_rel_vk`
give them, the closed form as `skin_float_error_vk` bounds it (95 u). The C/GLSL replay finds 1.1e-4
relative on the whole BSDF value. -/
theorem skin_pipeline_error_vk {τh vh : ℚ} {τ v r : ℝ} (hτ : 0 ≤ τ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hvh0 : 0 ≤ vh) (hvh1 : vh ≤ 1) (hT : Rel (τh : ℝ) τ (47 / 10000000))
    (hV : Rel (vh : ℝ) v (34 / 1000000))
    (hf : |clamp01 r - (albedo fittedCoef τh vh : ℝ)| ≤ 95 * u) :
    |clamp01 r - albedoR fittedCoef τ v| ≤ 2 / 10000 := by
  obtain ⟨α, hα, hτh⟩ := hT
  obtain ⟨β, hβ, hvh⟩ := hV
  have hdv : |(vh : ℝ) - v| ≤ 34 / 1000000 := by
    rw [hvh, show v * (1 + β) - v = v * β by ring, abs_mul, abs_of_nonneg hv0]
    nlinarith [abs_nonneg β]
  have hi := skin_input_error fittedCoef fittedCoef_valid hτ (by norm_num) hα hv0 hv1
    (show (0 : ℝ) ≤ vh by exact_mod_cast hvh0) (show (vh : ℝ) ≤ 1 by exact_mod_cast hvh1)
  rw [albedoR_cast, hτh] at hf
  have h : |clamp01 r - albedoR fittedCoef τ v| ≤ 95 * u + ((1 / (1 - 47 / 10000000) ^ 6 -
      1 / (1 + 47 / 10000000) ^ 6) + (fittedCoef.R0 * (1 + fittedCoef.K1 + 2 * fittedCoef.K2) +
      2 * fittedCoef.B) * |(vh : ℝ) - v|) :=
    (abs_sub_le _ _ _).trans (add_le_add hf hi)
  refine h.trans ?_
  have hL : (0 : ℝ) ≤ fittedCoef.R0 * (1 + fittedCoef.K1 + 2 * fittedCoef.K2) + 2 * fittedCoef.B := by
    norm_num [fittedCoef]
  have e1 : ((fittedCoef.R0 : ℚ) : ℝ) * (1 + (fittedCoef.K1 : ℝ) + 2 * fittedCoef.K2) + 2 * fittedCoef.B ≤ 31 / 10 := by
    norm_num [fittedCoef]
  have := mul_le_mul_of_nonneg_left hdv hL
  nlinarith [show (95 : ℝ) * u + (1 / (1 - 47 / 10000000) ^ 6 - 1 / (1 + 47 / 10000000) ^ 6) +
      31 / 10 * (34 / 1000000) ≤ 2 / 10000 by norm_num [u], abs_nonneg ((vh : ℝ) - v)]

end MtlxSpec.LightBsdfSkinInputs
