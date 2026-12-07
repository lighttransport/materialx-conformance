import HairSpec.TiltGrid

/-!
# Certified constants for the tilted-lobe certificates

Kernel-computable enclosures of `sin`/`cos` (a Taylor base on `[a, b] ⊂ [0, 1]`
followed by outward-rounded angle doublings) and of the longitudinal normalizer
`1 / (2 v sinh (1/v))`.
-/

namespace HairSpec.TiltQ

open Real

/-- Enclosure of `(sin y, cos y)` as `[sl, sh] × [cl, ch]`. -/
structure SC where
  sl : ℚ
  sh : ℚ
  cl : ℚ
  ch : ℚ

def SC.Encl (q : SC) (y : ℝ) : Prop :=
  0 ≤ q.sl ∧ 0 ≤ q.cl ∧ ((q.sl : ℝ) ≤ sin y ∧ sin y ≤ q.sh) ∧ ((q.cl : ℝ) ≤ cos y ∧ cos y ≤ q.ch)

def scBase (a b : ℚ) : SC :=
  ⟨rdn (a - a ^ 3 / 6 - b ^ 5 / 100), rup (b - b ^ 3 / 6 + b ^ 5 / 100),
    rdn (1 - b ^ 2 / 2), rup (1 - a ^ 2 / 2 + b ^ 4 * (5 / 96))⟩

def scDouble (q : SC) : SC :=
  ⟨rdn (2 * q.sl * q.cl), rup (2 * q.sh * q.ch), rdn (1 - 2 * q.sh ^ 2), rup (1 - 2 * q.sl ^ 2)⟩

def scIter (q : SC) : ℕ → SC
  | 0 => q
  | k + 1 => scDouble (scIter q k)

def scIterOK (q : SC) : ℕ → Bool
  | 0 => decide (0 ≤ q.sl) && decide (0 ≤ q.cl)
  | k + 1 => scIterOK q k && decide (0 ≤ (scIter q (k + 1)).sl) && decide (0 ≤ (scIter q (k + 1)).cl)

lemma scBase_encl {a b : ℚ} {y : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hy : (a : ℝ) ≤ y ∧ y ≤ b)
    (hok : 0 ≤ (scBase a b).sl ∧ 0 ≤ (scBase a b).cl) : (scBase a b).Encl y := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  have hy0 : 0 ≤ y := le_trans ha' hy.1
  have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith [hy.2]
  have hs := Real.sin_bound hy1
  have hc := Real.cos_bound hy1
  rw [abs_of_nonneg hy0] at hs hc
  rw [abs_le] at hs hc
  have hc2 := Real.one_sub_sq_div_two_le_cos (x := y)
  have p5 : y ^ 5 ≤ (b : ℝ) ^ 5 := pow_le_pow_left₀ hy0 hy.2 5
  have p4 : y ^ 4 ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ hy0 hy.2 4
  have p2a : (a : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ha' hy.1 2
  have p2b : y ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ hy0 hy.2 2
  -- `x - x³/6` is increasing on `[0, 1]`
  have mono : ∀ {u w : ℝ}, 0 ≤ u → u ≤ w → w ≤ 1 → u - u ^ 3 / 6 ≤ w - w ^ 3 / 6 := by
    intro u w hu huw hw
    have h3 : w ^ 2 + w * u + u ^ 2 ≤ 3 := by nlinarith
    have h4 : (w - u) * (w ^ 2 + w * u + u ^ 2) ≤ (w - u) * 3 :=
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr huw)
    nlinarith
  have m1 := mono ha' hy.1 (by linarith [hy.2])
  have m2 := mono hy0 hy.2 hb'
  refine ⟨hok.1, hok.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold scBase; refine (rdn_le_real _).trans ?_; push_cast; linarith [hs.1]
  · unfold scBase; refine le_trans ?_ (le_rup_real _); push_cast; linarith [hs.2]
  · unfold scBase; refine (rdn_le_real _).trans ?_; push_cast; linarith
  · unfold scBase; refine le_trans ?_ (le_rup_real _); push_cast; nlinarith [hc.2]

lemma scDouble_encl {q : SC} {y : ℝ} (h : q.Encl y)
    (hok : 0 ≤ (scDouble q).sl ∧ 0 ≤ (scDouble q).cl) : (scDouble q).Encl (2 * y) := by
  obtain ⟨hs0, hc0, ⟨hs1, hs2⟩, ⟨hc1, hc2⟩⟩ := h
  have hs0' : (0 : ℝ) ≤ q.sl := by exact_mod_cast hs0
  have hc0' : (0 : ℝ) ≤ q.cl := by exact_mod_cast hc0
  refine ⟨hok.1, hok.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold scDouble; refine (rdn_le_real _).trans ?_; push_cast; rw [sin_two_mul]
    have := mul_le_mul hs1 hc1 hc0' (le_trans hs0' hs1)
    linarith
  · unfold scDouble; refine le_trans ?_ (le_rup_real _); push_cast; rw [sin_two_mul]
    have := mul_le_mul hs2 hc2 (le_trans hc0' hc1) (le_trans (le_trans hs0' hs1) hs2)
    linarith
  · unfold scDouble; refine (rdn_le_real _).trans ?_; push_cast
    rw [cos_two_mul, cos_sq']
    have : sin y ^ 2 ≤ (q.sh : ℝ) ^ 2 := pow_le_pow_left₀ (le_trans hs0' hs1) hs2 2
    linarith
  · unfold scDouble; refine le_trans ?_ (le_rup_real _); push_cast
    rw [cos_two_mul, cos_sq']
    have : (q.sl : ℝ) ^ 2 ≤ sin y ^ 2 := pow_le_pow_left₀ hs0' hs1 2
    linarith

lemma scIter_encl {q : SC} {y : ℝ} (h : q.Encl y) :
    ∀ k, scIterOK q k = true → (scIter q k).Encl (2 ^ k * y)
  | 0, _ => by simpa [scIter] using h
  | k + 1, hok => by
    simp only [scIterOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    have ih := scIter_encl h k hok.1.1
    have := scDouble_encl ih ⟨hok.1.2, hok.2⟩
    rw [pow_succ, mul_comm (2 ^ k : ℝ) 2, mul_assoc]
    exact this

/-! ## Normalizer `1/(2 v sinh(1/v))` -/

def zLo (v : ℚ) : ℚ := rdn (1 / (2 * v * ((expHi (1 / v) - expLo (-(1 / v))) / 2)))
def zHi (v : ℚ) : ℚ := rup (1 / (2 * v * ((expLo (1 / v) - expHi (-(1 / v))) / 2)))

def zOK (v : ℚ) : Bool :=
  decide (0 < v) && decide (1 / v ≤ 8) && decide (0 < expLo (1 / v) - expHi (-(1 / v)))

lemma z_encl {v : ℚ} (hok : zOK v = true) :
    ((zLo v : ℚ) : ℝ) ≤ 1 / (2 * (v : ℝ) * sinh (1 / (v : ℝ))) ∧
      1 / (2 * (v : ℝ) * sinh (1 / (v : ℝ))) ≤ ((zHi v : ℚ) : ℝ) := by
  unfold zOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hv, h8⟩, hpos⟩ := hok
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hq : |((1 / v : ℚ) : ℝ)| ≤ 8 := by
    rw [abs_of_pos (by push_cast; positivity)]; exact_mod_cast h8
  have hq' : |((-(1 / v) : ℚ) : ℝ)| ≤ 8 := by rw [Rat.cast_neg, abs_neg]; exact hq
  obtain ⟨e1, e2⟩ := exp_encl hq
  obtain ⟨f1, f2⟩ := exp_encl hq'
  push_cast at e1 e2 f1 f2
  have hsh : sinh (1 / (v : ℝ)) = (exp (1 / v) - exp (-(1 / v))) / 2 := Real.sinh_eq _
  have hposR : (0 : ℝ) < (expLo (1 / v) : ℝ) - (expHi (-(1 / v)) : ℝ) := by exact_mod_cast hpos
  have hshL : ((expLo (1 / v) : ℚ) : ℝ) - expHi (-(1 / v)) ≤ exp (1 / v) - exp (-(1 / v)) := by
    linarith
  have hshH : exp (1 / (v : ℝ)) - exp (-(1 / v)) ≤ ((expHi (1 / v) : ℚ) : ℝ) - expLo (-(1 / v)) := by
    linarith
  rw [hsh]
  have h2v : (0 : ℝ) < 2 * v := by positivity
  have dL : (0 : ℝ) < 2 * v * ((((expLo (1 / v) : ℚ) : ℝ) - ((expHi (-(1 / v)) : ℚ) : ℝ)) / 2) := by
    have := hposR; positivity
  have dT : (0 : ℝ) < 2 * v * ((exp (1 / (v : ℝ)) - exp (-(1 / v))) / 2) := by
    have : 0 < exp (1 / (v : ℝ)) - exp (-(1 / v)) := lt_of_lt_of_le hposR hshL
    positivity
  constructor
  · unfold zLo; refine (rdn_le_real _).trans ?_; push_cast
    apply one_div_le_one_div_of_le dT
    nlinarith
  · unfold zHi; refine le_trans ?_ (le_rup_real _); push_cast
    apply one_div_le_one_div_of_le dL
    nlinarith

/-! ## Splitting a grid into chunks -/

lemma gridPt_shift (m : ℕ) (A : ℤ) (n1 k : ℕ) :
    gridPt m A (n1 + k) = gridPt m (A + n1) k := by
  unfold gridPt; push_cast; ring_nf

lemma gridLo_append (L : LobeC) (m : ℕ) (A : ℤ) (n1 n2 : ℕ) {A' : ℤ} (hA : A' = A + n1) :
    gridLo L m A (n1 + n2) = gridLo L m A n1 + gridLo L m A' n2 := by
  subst hA
  unfold gridLo
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [gridPt_shift, show n1 + k + 1 = n1 + (k + 1) by ring, gridPt_shift]

lemma gridHi_append (L : LobeC) (m : ℕ) (A : ℤ) (n1 n2 : ℕ) {A' : ℤ} (hA : A' = A + n1) :
    gridHi L m A (n1 + n2) = gridHi L m A n1 + gridHi L m A' n2 := by
  subst hA
  unfold gridHi
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [gridPt_shift, show n1 + k + 1 = n1 + (k + 1) by ring, gridPt_shift]

lemma gridOK_append (L : LobeC) (m : ℕ) (A : ℤ) (n1 n2 : ℕ) {A' : ℤ} (hA : A' = A + n1)
    (h1 : gridOK L m A n1 = true) (h2 : gridOK L m A' n2 = true) :
    gridOK L m A (n1 + n2) = true := by
  subst hA
  unfold gridOK at *
  rw [List.all_eq_true] at *
  intro k hk
  rw [List.mem_range] at hk
  by_cases hk1 : k < n1
  · exact h1 k (List.mem_range.mpr hk1)
  · obtain ⟨j, rfl⟩ : ∃ j, k = n1 + j := ⟨k - n1, by omega⟩
    have := h2 j (List.mem_range.mpr (by omega))
    rw [gridPt_shift, show n1 + j + 1 = n1 + (j + 1) by ring, gridPt_shift]
    exact this

/-- A chunk certificate: the grid is valid and its lower sum is at least `q`. -/
def chunkLo (L : LobeC) (m : ℕ) (A : ℤ) (n : ℕ) (q : ℚ) : Bool :=
  gridOK L m A n && decide (q ≤ gridLo L m A n)

def chunkHi (L : LobeC) (m : ℕ) (A : ℤ) (n : ℕ) (q : ℚ) : Bool :=
  gridOK L m A n && decide (gridHi L m A n ≤ q)

lemma chunkLo_spec {L : LobeC} {m : ℕ} {A : ℤ} {n : ℕ} {q : ℚ} (h : chunkLo L m A n q = true) :
    gridOK L m A n = true ∧ q ≤ gridLo L m A n := by
  unfold chunkLo at h; simpa using h

lemma chunkHi_spec {L : LobeC} {m : ℕ} {A : ℤ} {n : ℕ} {q : ℚ} (h : chunkHi L m A n q = true) :
    gridOK L m A n = true ∧ gridHi L m A n ≤ q := by
  unfold chunkHi at h; simpa using h

/-- Concatenate two lower chunks. -/
lemma chunkLo_append {L : LobeC} {m : ℕ} {A A' : ℤ} {n1 n2 : ℕ} {q1 q2 : ℚ}
    (hA : A' = A + n1)
    (h1 : gridOK L m A n1 = true ∧ q1 ≤ gridLo L m A n1)
    (h2 : gridOK L m A' n2 = true ∧ q2 ≤ gridLo L m A' n2) :
    gridOK L m A (n1 + n2) = true ∧ q1 + q2 ≤ gridLo L m A (n1 + n2) := by
  refine ⟨gridOK_append L m A n1 n2 hA h1.1 h2.1, ?_⟩
  rw [gridLo_append L m A n1 n2 hA]
  linarith [h1.2, h2.2]

lemma chunkHi_append {L : LobeC} {m : ℕ} {A A' : ℤ} {n1 n2 : ℕ} {q1 q2 : ℚ}
    (hA : A' = A + n1)
    (h1 : gridOK L m A n1 = true ∧ gridHi L m A n1 ≤ q1)
    (h2 : gridOK L m A' n2 = true ∧ gridHi L m A' n2 ≤ q2) :
    gridOK L m A (n1 + n2) = true ∧ gridHi L m A (n1 + n2) ≤ q1 + q2 := by
  refine ⟨gridOK_append L m A n1 n2 hA h1.1 h2.1, ?_⟩
  rw [gridHi_append L m A n1 n2 hA]
  linarith [h1.2, h2.2]

end HairSpec.TiltQ
