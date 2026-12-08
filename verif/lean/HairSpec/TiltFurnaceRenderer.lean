import HairSpec.TiltFurnaceChunks
import HairSpec.Roughness
import HairSpec.Attenuation

/-!
# The tilted white furnace at LightRT's configuration 5

LightRT's white furnace (`tests/lightrt_hair_geometry.cc`, configuration 5 with the
default cuticle angle) measured `E = 1.109955` at `θ_o = 0.65`, `h = 0.7`,
longitudinal roughness `0.8`, `η = 1.55`, cuticle angle `0.55` (`α = π/20 ≈ 0.157`),
`σ_a = 0`, unit tints. The renderer integrates over incident directions with
`dω = cos θ_i dθ_i dφ`; each azimuthal lobe integrates to `1` over `φ` and, with
`σ_a = 0`, `T = 1`, so

`E = Σ_p A_p(F, 1) · ∫ M_p(θ_i + (2 - 3p) α, θ_o) cos θ_i dθ_i`

(TRRT unshifted, PBRSpec L2392-2400). `hairWhiteFurnace_tilt_cfg5` proves
`11/10 < E < 28/25`: the drift the renderer measured is a property of the spec.
The three tilted integrals are enclosed by kernel-checked Riemann sums
(`TiltFurnaceChunks`), the TRRT integral is exactly `1`, and `F` is enclosed in
`[7855, 7857]·10⁻⁵`.

SPEC-ISSUE: HAIR-006 — the tilted `M_p` is not renormalized, so the lossless furnace exceeds 1.
-/

namespace HairSpec

open Real MeasureTheory TiltQ

/-! ## Constants -/

lemma piL_le : ((πL : ℚ) : ℝ) ≤ π := by
  have := Real.pi_gt_d20; unfold πL; push_cast; norm_num at this ⊢; linarith

lemma le_piH : π ≤ ((πH : ℚ) : ℝ) := by
  have := Real.pi_lt_d20; unfold πH; push_cast; norm_num at this ⊢; linarith

lemma baseπ_encl : baseπ.Encl (π / 40) := by
  have h1 := piL_le; have h2 := le_piH
  apply scBase_encl (by unfold πL; norm_num) (by unfold πH; norm_num)
  · constructor
    · push_cast; linarith
    · push_cast; linarith
  · constructor <;> decide +kernel

lemma scO_encl : scO.Encl (13 / 20) := by
  have hb : baseO.Encl (13 / 160) := by
    apply scBase_encl (by norm_num) (by norm_num) (by push_cast; norm_num)
    constructor <;> decide +kernel
  have := scIter_encl hb 3 (by decide +kernel)
  have e : (2 : ℝ) ^ 3 * (13 / 160) = 13 / 20 := by norm_num
  rw [e] at this
  exact this

lemma scπ_encl (k : ℕ) (hk : scIterOK baseπ k = true) :
    (scIter baseπ k).Encl (2 ^ k * (π / 40)) :=
  scIter_encl baseπ_encl k hk

lemma mkLobe_encl (v : ℚ) (q : SC) (neg : Bool) {y : ℝ} (hq : q.Encl y)
    (hv : 0 < v) (hso : 0 < scO.sl) (hz : zOK v = true) (hz0 : 0 ≤ zLo v) :
    (mkLobe v q neg).Encl (sin (13 / 20)) (cos (13 / 20))
      (cos (if neg then -y else y)) (sin (if neg then -y else y)) := by
  obtain ⟨o0, o1, ⟨o2, o3⟩, ⟨o4, o5⟩⟩ := scO_encl
  obtain ⟨_, _, ⟨q2, q3⟩, ⟨q4, q5⟩⟩ := hq
  have hzz := z_encl hz
  cases neg
  · exact ⟨hv, hso, o1, hz0, ⟨o2, o3⟩, ⟨o4, o5⟩, ⟨q4, q5⟩, ⟨q2, q3⟩, hzz⟩
  · simp only [ite_true, cos_neg, sin_neg]
    refine ⟨hv, hso, o1, hz0, ⟨o2, o3⟩, ⟨o4, o5⟩, ⟨q4, q5⟩, ⟨?_, ?_⟩, hzz⟩
    · simp only [mkLobe, ite_true]; push_cast; linarith
    · simp only [mkLobe, ite_true]; push_cast; linarith

/-! ## Edges of the half-angle range -/

lemma tan_edge_lo {s : ℝ} (h1 : -(π / 2) < s) (h2 : s < π / 2) :
    tan ((s - π / 2) / 2) = (sin s - 1) / cos s := by
  set φ := (s - π / 2) / 2 with hφ
  have hs : s = 2 * φ + π / 2 := by rw [hφ]; ring
  have hc : 0 < cos φ := Real.cos_pos_of_mem_Ioo ⟨by rw [hφ]; linarith, by rw [hφ]; linarith⟩
  have hsn : sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by rw [hφ]; linarith)
    (by rw [hφ]; linarith)
  rw [tan_eq_sin_div_cos, hs, sin_add, cos_add, sin_pi_div_two, cos_pi_div_two, sin_two_mul,
    cos_two_mul]
  have hsq := sin_sq_add_cos_sq φ
  rw [div_eq_div_iff hc.ne' (by nlinarith)]
  nlinarith

lemma tan_edge_hi {s : ℝ} (h1 : -(π / 2) < s) (h2 : s < π / 2) :
    tan ((s + π / 2) / 2) = (1 + sin s) / cos s := by
  set φ := (s + π / 2) / 2 with hφ
  have hs : s = 2 * φ - π / 2 := by rw [hφ]; ring
  have hc : 0 < cos φ := Real.cos_pos_of_mem_Ioo ⟨by rw [hφ]; linarith, by rw [hφ]; linarith⟩
  have hsp : 0 < sin φ := Real.sin_pos_of_pos_of_lt_pi (by rw [hφ]; linarith) (by rw [hφ]; linarith)
  rw [tan_eq_sin_div_cos, hs, sin_sub, cos_sub, sin_pi_div_two, cos_pi_div_two, sin_two_mul,
    cos_two_mul]
  have hsq := sin_sq_add_cos_sq φ
  rw [div_eq_div_iff hc.ne' (by nlinarith)]
  nlinarith

/-- Edge comparisons from the `LobeC` enclosures of `cos s`, `sin s`. -/
lemma edges_of (L : LobeC) {so co s : ℝ} (hL : L.Encl so co (cos s) (sin s))
    (h1 : -(π / 2) < s) (h2 : s < π / 2) {m : ℕ} (_hm : 0 < m) {A A' : ℤ} {n n' : ℕ}
    (hcs : 0 < L.csL)
    (hA : (A : ℚ) / m ≤ 0 ∧ L.ssH - 1 ≤ (A : ℚ) / m * L.csH)
    (hB : 0 ≤ ((A : ℚ) + n) / m ∧ ((A : ℚ) + n) / m * L.csH ≤ 1 + L.ssL)
    (hA' : (A' : ℚ) / m ≤ 0 ∧ (A' : ℚ) / m * L.csL ≤ L.ssL - 1)
    (hB' : 0 ≤ ((A' : ℚ) + n') / m ∧ 1 + L.ssH ≤ ((A' : ℚ) + n') / m * L.csL) :
    tan ((s - π / 2) / 2) ≤ ((gridPt m A 0 : ℚ) : ℝ) ∧
    ((gridPt m A n : ℚ) : ℝ) ≤ tan ((s + π / 2) / 2) ∧
    ((gridPt m A' 0 : ℚ) : ℝ) ≤ tan ((s - π / 2) / 2) ∧
    tan ((s + π / 2) / 2) ≤ ((gridPt m A' n' : ℚ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, ⟨c1, c2⟩, ⟨s1, s2⟩, _⟩ := hL
  have hcsR : (0 : ℝ) < L.csL := by exact_mod_cast hcs
  have hc : 0 < cos s := lt_of_lt_of_le hcsR c1
  rw [tan_edge_lo h1 h2, tan_edge_hi h1 h2]
  simp only [gridPt_cast, Nat.cast_zero, add_zero]
  have cA : ((A : ℚ) / m : ℝ) ≤ 0 ∧ ((L.ssH : ℚ) : ℝ) - 1 ≤ ((A : ℚ) / m : ℝ) * L.csH := by
    constructor <;> [exact_mod_cast hA.1; exact_mod_cast hA.2]
  have cB : (0 : ℝ) ≤ (((A : ℚ) + n) / m : ℚ) ∧ ((((A : ℚ) + n) / m : ℚ) : ℝ) * L.csH ≤ 1 + L.ssL := by
    constructor <;> [exact_mod_cast hB.1; exact_mod_cast hB.2]
  have cA' : ((A' : ℚ) / m : ℝ) ≤ 0 ∧ ((A' : ℚ) / m : ℝ) * L.csL ≤ (L.ssL : ℝ) - 1 := by
    constructor <;> [exact_mod_cast hA'.1; exact_mod_cast hA'.2]
  have cB' : (0 : ℝ) ≤ (((A' : ℚ) + n') / m : ℚ) ∧ 1 + (L.ssH : ℝ) ≤ ((((A' : ℚ) + n') / m : ℚ) : ℝ) * L.csL := by
    constructor <;> [exact_mod_cast hB'.1; exact_mod_cast hB'.2]
  push_cast at cA cB cA' cB'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hc]; nlinarith [mul_le_mul_of_nonpos_left c2 cA.1]
  · rw [le_div_iff₀ hc]; nlinarith [mul_le_mul_of_nonneg_left c2 cB.1]
  · rw [le_div_iff₀ hc]; nlinarith [mul_le_mul_of_nonpos_left c1 cA'.1]
  · rw [div_le_iff₀ hc]; nlinarith [mul_le_mul_of_nonneg_left c1 cB'.1]

/-! ## One lobe -/

/-- Incident-side albedo of a lobe tilted by `s`. -/
noncomputable def tiltAlbedo (v thetaO s : ℝ) : ℝ :=
  ∫ θ in (-(π / 2))..(π / 2), hairMp v (sin (θ + s)) (cos (θ + s)) (sin thetaO) (cos thetaO) * cos θ

/-- From a `LobeC` enclosure, the edge data and two chunk certificates to an
enclosure of the tilted albedo. -/
lemma tiltAlbedo_cert (L : LobeC) {s : ℝ} (q : SC) (neg : Bool) {y : ℝ} (hq : q.Encl y)
    (hL0 : L = mkLobe L.v q neg) (hy : s = if neg then -y else y)
    (h1 : -(π / 2) < s) (h2 : s < π / 2)
    (hv : 0 < L.v) (hso : 0 < scO.sl) (hz : zOK L.v = true) (hz0 : 0 ≤ zLo L.v)
    {m : ℕ} (hm : 0 < m) {A A' : ℤ} {n n' : ℕ} (hcs : 0 < L.csL)
    (hA : (A : ℚ) / m ≤ 0 ∧ L.ssH - 1 ≤ (A : ℚ) / m * L.csH)
    (hB : 0 ≤ ((A : ℚ) + n) / m ∧ ((A : ℚ) + n) / m * L.csH ≤ 1 + L.ssL)
    (hA' : (A' : ℚ) / m ≤ 0 ∧ (A' : ℚ) / m * L.csL ≤ L.ssL - 1)
    (hB' : 0 ≤ ((A' : ℚ) + n') / m ∧ 1 + L.ssH ≤ ((A' : ℚ) + n') / m * L.csL)
    {lo hi : ℚ} (hlo : gridOK L m A n = true ∧ lo ≤ gridLo L m A n)
    (hhi : gridOK L m A' n' = true ∧ gridHi L m A' n' ≤ hi) :
    (lo : ℝ) ≤ tiltAlbedo L.v (13 / 20) s ∧ tiltAlbedo L.v (13 / 20) s ≤ hi := by
  have hL : L.Encl (sin (13 / 20)) (cos (13 / 20)) (cos s) (sin s) := by
    rw [hy]; rw [hL0]; exact mkLobe_encl L.v q neg hq hv hso hz hz0
  obtain ⟨e1, e2, e3, e4⟩ := edges_of L hL h1 h2 hm hcs hA hB hA' hB'
  have hb := lobe_bounds L hL h1 h2 hm e1 e2 e3 e4 hlo.1 hhi.1
  unfold tiltAlbedo
  have l1 : (lo : ℝ) ≤ ((gridLo L m A n : ℚ) : ℝ) := by exact_mod_cast hlo.2
  have l2 : ((gridHi L m A' n' : ℚ) : ℝ) ≤ hi := by exact_mod_cast hhi.2
  exact ⟨l1.trans hb.1, hb.2.trans l2⟩

lemma vR_cast : ((vR : ℚ) : ℝ) = hairVarianceFit (4 / 5) := by
  unfold vR hairVarianceFit; push_cast; norm_num

lemma alpha_cfg5 : π * (11 / 20) - π / 2 = π / 20 := by ring

theorem tiltAlbedo_R_cfg5 :
    (442858540479 / 500000000000 : ℝ) ≤ tiltAlbedo (hairVarianceFit (4 / 5)) (13 / 20) (π / 10) ∧
      tiltAlbedo (hairVarianceFit (4 / 5)) (13 / 20) (π / 10) ≤ (450197255667 / 500000000000 : ℝ) := by
  have hq := scπ_encl 2 (by decide +kernel)
  have e : (2 : ℝ) ^ 2 * (π / 40) = π / 10 := by ring
  rw [e] at hq
  have h := tiltAlbedo_cert LR (s := π / 10) _ false hq rfl (by simp)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gR_lo gR_hi
  have hv : ((LR.v : ℚ) : ℝ) = hairVarianceFit (4 / 5) := vR_cast
  rw [hv] at h
  push_cast at h
  exact h

theorem tiltAlbedo_TT_cfg5 :
    (1126714453591 / 1000000000000 : ℝ) ≤
        tiltAlbedo (hairLobeVariance (hairVarianceFit (4 / 5)) (1 / 2)) (13 / 20) (-(π / 20)) ∧
      tiltAlbedo (hairLobeVariance (hairVarianceFit (4 / 5)) (1 / 2)) (13 / 20) (-(π / 20)) ≤
        (11437364143 / 10000000000 : ℝ) := by
  have hq := scπ_encl 1 (by decide +kernel)
  have e : (2 : ℝ) ^ 1 * (π / 40) = π / 20 := by ring
  rw [e] at hq
  have h := tiltAlbedo_cert LTT (s := -(π / 20)) _ true hq rfl (by simp)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gTT_lo gTT_hi
  have hv : ((LTT.v : ℚ) : ℝ) = hairLobeVariance (hairVarianceFit (4 / 5)) (1 / 2) := by
    rw [← vR_cast]; unfold hairLobeVariance; simp only [LTT, mkLobe]; push_cast; ring
  rw [hv] at h
  push_cast at h
  exact h

theorem tiltAlbedo_TRT_cfg5 :
    (1046078043841 / 1000000000000 : ℝ) ≤
        tiltAlbedo (hairLobeVariance (hairVarianceFit (4 / 5)) 2) (13 / 20) (-(π / 5)) ∧
      tiltAlbedo (hairLobeVariance (hairVarianceFit (4 / 5)) 2) (13 / 20) (-(π / 5)) ≤
        (1060716637043 / 1000000000000 : ℝ) := by
  have hq := scπ_encl 3 (by decide +kernel)
  have e : (2 : ℝ) ^ 3 * (π / 40) = π / 5 := by ring
  rw [e] at hq
  have h := tiltAlbedo_cert LTRT (s := -(π / 5)) _ true hq rfl (by simp)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) gTRT_lo gTRT_hi
  have hv : ((LTRT.v : ℚ) : ℝ) = hairLobeVariance (hairVarianceFit (4 / 5)) 2 := by
    rw [← vR_cast]; unfold hairLobeVariance; simp only [LTRT, mkLobe]; push_cast; ring
  rw [hv] at h
  push_cast at h
  exact h

/-! ## Fresnel at `cos θ_o cos γ_o` -/

set_option maxHeartbeats 1000000 in
theorem hairFresnel_cfg5 :
    (7855 / 100000 : ℝ) ≤ hairFresnel (31 / 20) (cos (13 / 20)) (√(1 - (7 / 10) ^ 2)) ∧
      hairFresnel (31 / 20) (cos (13 / 20)) (√(1 - (7 / 10) ^ 2)) ≤ (7857 / 100000 : ℝ) := by
  obtain ⟨_, _, _, ⟨o4, o5⟩⟩ := scO_encl
  have h1 : (796083 / 1000000 : ℚ) ≤ scO.cl := by decide +kernel
  have h2 : scO.ch ≤ (796085 / 1000000 : ℚ) := by decide +kernel
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h1' h2'
  have co1 : (796083 / 1000000 : ℝ) ≤ cos (13 / 20) := le_trans h1' o4
  have co2 : cos (13 / 20) ≤ (796085 / 1000000 : ℝ) := le_trans o5 h2'
  have e51 : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 100 := by norm_num
  rw [e51]
  set a := √(51 / 100 : ℝ) with ha
  have ha2 : a ^ 2 = 51 / 100 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have a1 : (714142 / 1000000 : ℝ) ≤ a := by nlinarith
  have a2 : a ≤ (714143 / 1000000 : ℝ) := by nlinarith
  set c := cos (13 / 20) * a with hc
  have c1 : (568515 / 1000000 : ℝ) ≤ c := by
    have := mul_le_mul co1 a1 (by norm_num) (by linarith); rw [hc]; linarith
  have c2 : c ≤ (568520 / 1000000 : ℝ) := by
    have := mul_le_mul co2 a2 ha0 (by norm_num); rw [hc]; linarith
  unfold hairFresnel MtlxSpec.dielectricFresnel
  rw [← hc, ite_eq_right_of_eq_false _ _ (eq_false (by nlinarith [sq_nonneg c]))]
  dsimp only
  set g := √((31 / 20 : ℝ) ^ 2 + c ^ 2 - 1) with hg
  have hg2 : g ^ 2 = (31 / 20 : ℝ) ^ 2 + c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have g1 : (1313662 / 1000000 : ℝ) ≤ g := by nlinarith
  have g2 : g ≤ (1313666 / 1000000 : ℝ) := by nlinarith
  -- r = (g - c)/(g + c)
  have hgc : 0 < g + c := by linarith
  have r1 : (1313662 / 1000000 - 568520 / 1000000) / (1313662 / 1000000 + 568520 / 1000000 : ℝ) ≤
      (g - c) / (g + c) := by
    rw [div_le_div_iff₀ (by norm_num) hgc]
    have k1 := mul_le_mul_of_nonneg_right g1 (show (0 : ℝ) ≤ 568520 / 1000000 by norm_num)
    have k2 := mul_le_mul_of_nonneg_left c2 (show (0 : ℝ) ≤ 1313662 / 1000000 by norm_num)
    linear_combination (2 : ℝ) * k1 + 2 * k2
  have r2 : (g - c) / (g + c) ≤
      (1313666 / 1000000 - 568515 / 1000000) / (1313666 / 1000000 + 568515 / 1000000 : ℝ) := by
    rw [div_le_div_iff₀ hgc (by norm_num)]
    have k1 := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 1313666 / 1000000 by norm_num)
    have k2 := mul_le_mul_of_nonneg_right g2 (show (0 : ℝ) ≤ 568515 / 1000000 by norm_num)
    linear_combination (2 : ℝ) * k1 + 2 * k2
  -- q = (c(g+c) - 1)/(c(g-c) + 1)
  have hD : 0 < c * (g - c) + 1 := by nlinarith
  have N1 : (568515 / 1000000 : ℝ) * (1313662 / 1000000 + 568515 / 1000000) - 1 ≤ c * (g + c) - 1 := by
    nlinarith
  have N2 : c * (g + c) - 1 ≤ (568520 / 1000000 : ℝ) * (1313666 / 1000000 + 568520 / 1000000) - 1 := by
    nlinarith
  have D1 : (568515 / 1000000 : ℝ) * (1313662 / 1000000 - 568520 / 1000000) + 1 ≤ c * (g - c) + 1 := by
    nlinarith
  have D2 : c * (g - c) + 1 ≤ (568520 / 1000000 : ℝ) * (1313666 / 1000000 - 568515 / 1000000) + 1 := by
    nlinarith
  have hN0 : (0 : ℝ) < (568515 / 1000000 : ℝ) * (1313662 / 1000000 + 568515 / 1000000) - 1 := by norm_num
  have q1 : ((568515 / 1000000 : ℝ) * (1313662 / 1000000 + 568515 / 1000000) - 1) /
      ((568520 / 1000000 : ℝ) * (1313666 / 1000000 - 568515 / 1000000) + 1) ≤
      (c * (g + c) - 1) / (c * (g - c) + 1) := by
    apply div_le_div₀ (by linarith) N1 hD D2
  have q2 : (c * (g + c) - 1) / (c * (g - c) + 1) ≤
      ((568520 / 1000000 : ℝ) * (1313666 / 1000000 + 568520 / 1000000) - 1) /
      ((568515 / 1000000 : ℝ) * (1313662 / 1000000 - 568520 / 1000000) + 1) := by
    apply div_le_div₀ (by norm_num) N2 (by norm_num) D1
  set r := (g - c) / (g + c)
  set q := (c * (g + c) - 1) / (c * (g - c) + 1)
  have er : (g - c) ^ 2 / (g + c) ^ 2 = r ^ 2 := by rw [div_pow]
  have eq' : (c * (g + c) - 1) ^ 2 / (c * (g - c) + 1) ^ 2 = q ^ 2 := by rw [div_pow]
  rw [er, eq']
  have r0 : 0 ≤ r := le_trans (by norm_num) r1
  have q0 : 0 ≤ q := le_trans (by positivity) q1
  have rr1 := pow_le_pow_left₀ (by norm_num) r1 2
  have rr2 := pow_le_pow_left₀ r0 r2 2
  have qq1 := pow_le_pow_left₀ (by positivity) q1 2
  have qq2 := pow_le_pow_left₀ q0 q2 2
  constructor
  · have := mul_le_mul rr1 (add_le_add_left qq1 1) (by positivity) (sq_nonneg r)
    norm_num at this ⊢; nlinarith
  · have := mul_le_mul rr2 (add_le_add_left qq2 1) (by positivity) (by positivity)
    norm_num at this ⊢; nlinarith

/-! ## The furnace -/

/-- White-furnace incident-side albedo of `chiang_hair_bsdf` at LightRT's configuration 5:
`∑_p A_p(F, T = 1) · ∫ M_p(θ_i + (2 - 3p) α, θ_o) cos θ_i dθ_i` (TRRT unshifted, with the
TRT variance), `ℓ = 4/5`, cuticle angle `11/20`, `θ_o = 13/20`, `h = 7/10`, `η = 31/20`. -/
noncomputable def hairFurnaceCfg5 : ℝ :=
  let v := hairVarianceFit (4 / 5)
  let α := π * (11 / 20) - π / 2
  let F := hairFresnel (31 / 20) (cos (13 / 20)) (√(1 - (7 / 10) ^ 2))
  hairAttenuation .R F 1 * tiltAlbedo (hairLobeVariance v 1) (13 / 20) (hairTiltShift 0 α) +
  hairAttenuation .TT F 1 * tiltAlbedo (hairLobeVariance v (1 / 2)) (13 / 20) (hairTiltShift 1 α) +
  hairAttenuation .TRT F 1 * tiltAlbedo (hairLobeVariance v 2) (13 / 20) (hairTiltShift 2 α) +
  hairAttenuation .TRRT F 1 * tiltAlbedo (hairLobeVariance v 2) (13 / 20) 0

/-- **The tilted white furnace at the renderer's setting exceeds `1`:** `1.10 < E < 1.12`
(LightRT measured `1.109955`). -/
theorem hairWhiteFurnace_tilt_cfg5 : 11 / 10 < hairFurnaceCfg5 ∧ hairFurnaceCfg5 < 28 / 25 := by
  unfold hairFurnaceCfg5
  dsimp only
  obtain ⟨F1, F2⟩ := hairFresnel_cfg5
  set F := hairFresnel (31 / 20) (cos (13 / 20)) (√(1 - (7 / 10) ^ 2))
  have hs0 : hairTiltShift 0 (π * (11 / 20) - π / 2) = π / 10 := by
    unfold hairTiltShift; push_cast; ring
  have hs1 : hairTiltShift 1 (π * (11 / 20) - π / 2) = -(π / 20) := by
    unfold hairTiltShift; push_cast; ring
  have hs2 : hairTiltShift 2 (π * (11 / 20) - π / 2) = -(π / 5) := by
    unfold hairTiltShift; push_cast; ring
  have hv1 : hairLobeVariance (hairVarianceFit (4 / 5)) 1 = hairVarianceFit (4 / 5) := by
    unfold hairLobeVariance; ring
  rw [hs0, hs1, hs2, hv1]
  obtain ⟨R1, R2⟩ := tiltAlbedo_R_cfg5
  obtain ⟨T1, T2⟩ := tiltAlbedo_TT_cfg5
  obtain ⟨P1, P2⟩ := tiltAlbedo_TRT_cfg5
  have hvP : 0 < hairLobeVariance (hairVarianceFit (4 / 5)) 2 := by
    rw [← vR_cast]; unfold hairLobeVariance vR; norm_num
  have h1 : tiltAlbedo (hairLobeVariance (hairVarianceFit (4 / 5)) 2) (13 / 20) 0 = 1 := by
    unfold tiltAlbedo
    simpa [hairIncidentDensity] using hairIncidentDensity_integral_one hvP (13 / 20)
  rw [h1]
  set IR := tiltAlbedo (hairVarianceFit (4 / 5)) (13 / 20) (π / 10)
  set IT := tiltAlbedo (hairLobeVariance (hairVarianceFit (4 / 5)) (1 / 2)) (13 / 20) (-(π / 20))
  set IP := tiltAlbedo (hairLobeVariance (hairVarianceFit (4 / 5)) 2) (13 / 20) (-(π / 5))
  simp only [hairAttenuation]
  have hF1 : 1 - F * 1 = 1 - F := by ring
  rw [hF1]
  have hFne : (1 : ℝ) - F ≠ 0 := by linarith
  have eTRRT : (1 - F) ^ 2 * F ^ 2 * 1 ^ 3 / (1 - F) * 1 = (1 - F) * F ^ 2 := by
    field_simp
  rw [eTRRT]
  have hu0 : (0 : ℝ) ≤ 1 - F := by linarith
  have hR0 : (0 : ℝ) ≤ IR := le_trans (by norm_num) R1
  have hT0 : (0 : ℝ) ≤ IT := le_trans (by norm_num) T1
  have hP0 : (0 : ℝ) ≤ IP := le_trans (by norm_num) P1
  -- monotone pieces in `F`
  have a1 : (1 - 7857 / 100000 : ℝ) ^ 2 ≤ (1 - F) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have a2 : (1 - F) ^ 2 ≤ (1 - 7855 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hu0 (by linarith) 2
  have b1 : (1 - 7857 / 100000 : ℝ) ^ 2 * (7855 / 100000) ≤ (1 - F) ^ 2 * F :=
    mul_le_mul a1 F1 (by norm_num) (by positivity)
  have b2 : (1 - F) ^ 2 * F ≤ (1 - 7855 / 100000 : ℝ) ^ 2 * (7857 / 100000) :=
    mul_le_mul a2 F2 (by linarith) (by norm_num)
  have d1 : (1 - 7857 / 100000 : ℝ) * (7855 / 100000) ^ 2 ≤ (1 - F) * F ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) F1 2) (by norm_num) hu0
  have d2 : (1 - F) * F ^ 2 ≤ (1 - 7855 / 100000 : ℝ) * (7857 / 100000) ^ 2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) F2 2) (by positivity) (by norm_num)
  have t1 := mul_le_mul F1 R1 (by norm_num) (by linarith)
  have t2 := mul_le_mul F2 R2 hR0 (by norm_num)
  have u1 := mul_le_mul a1 T1 (by norm_num) (by positivity)
  have u2 := mul_le_mul a2 T2 hT0 (by norm_num)
  have w1 := mul_le_mul b1 P1 (by norm_num) (by positivity)
  have w2 := mul_le_mul b2 P2 hP0 (by norm_num)
  constructor
  · nlinarith
  · nlinarith

end HairSpec
