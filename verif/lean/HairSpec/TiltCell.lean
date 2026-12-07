import HairSpec.TiltFurnace

/-!
# Certified cells for the tilted-lobe integrand

Rational per-cell bounds of `tiltIntegrand` on `[t₀, t₁]`, valid when the cell lies
in one monotone piece of `halfS`, `halfC`, `halfJ` (split at `t = -1, 0, 1`), and
their soundness (`cellLo_sound`, `cellHi_sound`).
-/

namespace HairSpec.TiltQ

open Real HairSpec

def Sq (t : ℚ) : ℚ := 2 * t / (1 + t ^ 2)
def Cq (t : ℚ) : ℚ := (1 - t ^ 2) / (1 + t ^ 2)
def Jq (t : ℚ) : ℚ := 2 / (1 + t ^ 2)

lemma Sq_cast (t : ℚ) : ((Sq t : ℚ) : ℝ) = halfS t := by unfold Sq halfS; push_cast; rfl
lemma Cq_cast (t : ℚ) : ((Cq t : ℚ) : ℝ) = halfC t := by unfold Cq halfC; push_cast; rfl
lemma Jq_cast (t : ℚ) : ((Jq t : ℚ) : ℝ) = halfJ t := by unfold Jq halfJ; push_cast; rfl

/-! ## Monotone pieces -/

def piece (t0 t1 : ℚ) : Bool :=
  t0 ≤ t1 && (decide (t1 ≤ -1) || (decide (-1 ≤ t0) && decide (t1 ≤ 0)) ||
    (decide (0 ≤ t0) && decide (t1 ≤ 1)) || decide (1 ≤ t0))

lemma halfS_le_of {a b : ℝ} (hab : a ≤ b) (h : a * b ≤ 1) : halfS a ≤ halfS b := by
  unfold halfS
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h)]

lemma halfS_ge_of {a b : ℝ} (hab : a ≤ b) (h : 1 ≤ a * b) : halfS b ≤ halfS a := by
  unfold halfS
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h)]

lemma halfC_le_of {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : halfC b ≤ halfC a := by
  unfold halfC
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma halfJ_le_of {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : halfJ b ≤ halfJ a := by
  unfold halfJ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Inside a piece, `f t` lies between `f t₀` and `f t₁` for `f = S, C, J`. -/
lemma piece_between {t0 t1 : ℚ} (hp : piece t0 t1 = true) {t : ℝ}
    (ht : (t0 : ℝ) ≤ t ∧ t ≤ t1) :
    (min (halfS t0) (halfS t1) ≤ halfS t ∧ halfS t ≤ max (halfS t0) (halfS t1)) ∧
    (min (halfC t0) (halfC t1) ≤ halfC t ∧ halfC t ≤ max (halfC t0) (halfC t1)) ∧
    (min |halfC t0| |halfC t1| ≤ |halfC t| ∧ |halfC t| ≤ max |halfC t0| |halfC t1|) ∧
    (min (halfJ t0) (halfJ t1) ≤ halfJ t ∧ halfJ t ≤ max (halfJ t0) (halfJ t1)) := by
  unfold piece at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  obtain ⟨_, hp⟩ := hp
  obtain ⟨h0, h1⟩ := ht
  -- sign of `C` is constant on a piece (`|t| ≤ 1` or `|t| ≥ 1`)
  have key : ∀ {a b : ℝ}, a ≤ b → (a * b ≤ 1 ∧ 0 ≤ a * b ∨ 1 ≤ a * b) →
      (halfS a ≤ halfS b ∨ halfS b ≤ halfS a) := by
    intro a b hab h
    rcases h with h | h
    · exact Or.inl (halfS_le_of hab h.1)
    · exact Or.inr (halfS_ge_of hab h)
  rcases hp with ((hp | ⟨ha, hb⟩) | ⟨ha, hb⟩) | hp
  · -- t ≤ t1 ≤ -1
    have q1 : (t1 : ℝ) ≤ -1 := by exact_mod_cast hp
    have sA := halfS_ge_of h0 (by nlinarith); have sB := halfS_ge_of h1 (by nlinarith)
    have cA := halfC_le_of (a := t) (b := t0) (by nlinarith)
    have cB := halfC_le_of (a := t1) (b := t) (by nlinarith)
    have jA := halfJ_le_of (a := t) (b := t0) (by nlinarith)
    have jB := halfJ_le_of (a := t1) (b := t) (by nlinarith)
    have hc0 : halfC t0 ≤ 0 := by unfold halfC; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
    have hc : halfC t ≤ 0 := by unfold halfC; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
    have hc1 : halfC t1 ≤ 0 := by unfold halfC; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
    rw [abs_of_nonpos hc0, abs_of_nonpos hc, abs_of_nonpos hc1]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [min_le_iff, le_max_iff] <;> first | (left; linarith) | (right; linarith)
  · have qa : (-1 : ℝ) ≤ t0 := by exact_mod_cast ha
    have qb : (t1 : ℝ) ≤ 0 := by exact_mod_cast hb
    have sA := halfS_le_of h0 (by nlinarith); have sB := halfS_le_of h1 (by nlinarith)
    have cA := halfC_le_of (a := t) (b := t0) (by nlinarith)
    have cB := halfC_le_of (a := t1) (b := t) (by nlinarith)
    have jA := halfJ_le_of (a := t) (b := t0) (by nlinarith)
    have jB := halfJ_le_of (a := t1) (b := t) (by nlinarith)
    have hc0 : 0 ≤ halfC t0 := by unfold halfC; apply div_nonneg <;> nlinarith
    have hc : 0 ≤ halfC t := by unfold halfC; apply div_nonneg <;> nlinarith
    have hc1 : 0 ≤ halfC t1 := by unfold halfC; apply div_nonneg <;> nlinarith
    rw [abs_of_nonneg hc0, abs_of_nonneg hc, abs_of_nonneg hc1]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [min_le_iff, le_max_iff] <;> first | (left; linarith) | (right; linarith)
  · have qa : (0 : ℝ) ≤ t0 := by exact_mod_cast ha
    have qb : (t1 : ℝ) ≤ 1 := by exact_mod_cast hb
    have sA := halfS_le_of h0 (by nlinarith); have sB := halfS_le_of h1 (by nlinarith)
    have cA := halfC_le_of (a := t0) (b := t) (by nlinarith)
    have cB := halfC_le_of (a := t) (b := t1) (by nlinarith)
    have jA := halfJ_le_of (a := t0) (b := t) (by nlinarith)
    have jB := halfJ_le_of (a := t) (b := t1) (by nlinarith)
    have hc0 : 0 ≤ halfC t0 := by unfold halfC; apply div_nonneg <;> nlinarith
    have hc : 0 ≤ halfC t := by unfold halfC; apply div_nonneg <;> nlinarith
    have hc1 : 0 ≤ halfC t1 := by unfold halfC; apply div_nonneg <;> nlinarith
    rw [abs_of_nonneg hc0, abs_of_nonneg hc, abs_of_nonneg hc1]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [min_le_iff, le_max_iff] <;> first | (left; linarith) | (right; linarith)
  · have q0 : (1 : ℝ) ≤ t0 := by exact_mod_cast hp
    have sA := halfS_ge_of h0 (by nlinarith); have sB := halfS_ge_of h1 (by nlinarith)
    have cA := halfC_le_of (a := t0) (b := t) (by nlinarith)
    have cB := halfC_le_of (a := t) (b := t1) (by nlinarith)
    have jA := halfJ_le_of (a := t0) (b := t) (by nlinarith)
    have jB := halfJ_le_of (a := t) (b := t1) (by nlinarith)
    have hc0 : halfC t0 ≤ 0 := by unfold halfC; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
    have hc : halfC t ≤ 0 := by unfold halfC; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
    have hc1 : halfC t1 ≤ 0 := by unfold halfC; apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
    rw [abs_of_nonpos hc0, abs_of_nonpos hc, abs_of_nonpos hc1]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [min_le_iff, le_max_iff] <;> first | (left; linarith) | (right; linarith)

/-! ## Interval products -/

def mulLo (a b c d : ℚ) : ℚ := min (min (a * c) (a * d)) (min (b * c) (b * d))
def mulHi (a b c d : ℚ) : ℚ := max (max (a * c) (a * d)) (max (b * c) (b * d))

lemma mul_between {a b x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h1 hy),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h2 hy)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h2 hy),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h1 hy)⟩

lemma mul_mem {a b c d : ℚ} {x y : ℝ} (hx : (a : ℝ) ≤ x ∧ x ≤ b) (hy : (c : ℝ) ≤ y ∧ y ≤ d) :
    ((mulLo a b c d : ℚ) : ℝ) ≤ x * y ∧ x * y ≤ ((mulHi a b c d : ℚ) : ℝ) := by
  unfold mulLo mulHi
  push_cast
  obtain ⟨l1, u1⟩ := mul_between (y := y) hx.1 hx.2
  have ha := mul_between (y := (a : ℝ)) hy.1 hy.2
  have hb := mul_between (y := (b : ℝ)) hy.1 hy.2
  simp only [mul_comm _ (a : ℝ), mul_comm _ (b : ℝ)] at ha hb
  exact ⟨le_trans (min_le_min ha.1 hb.1) l1, le_trans u1 (max_le_max ha.2 hb.2)⟩

/-! ## Cell bounds -/

/-- Rational data of one tilted lobe: exact `v`, enclosures of `sin θ_o`, `cos θ_o`,
`cos s`, `sin s` and of `1/(2 v sinh(1/v))`. -/
structure LobeC where
  v : ℚ
  soL : ℚ
  soH : ℚ
  coL : ℚ
  coH : ℚ
  csL : ℚ
  csH : ℚ
  ssL : ℚ
  ssH : ℚ
  zL : ℚ
  zH : ℚ

/-- The real quantities a `LobeC` encloses. -/
def LobeC.Encl (L : LobeC) (so co cs ss : ℝ) : Prop :=
  0 < L.v ∧ 0 < L.soL ∧ 0 ≤ L.coL ∧ 0 ≤ L.zL ∧
  ((L.soL : ℝ) ≤ so ∧ so ≤ L.soH) ∧ ((L.coL : ℝ) ≤ co ∧ co ≤ L.coH) ∧
  ((L.csL : ℝ) ≤ cs ∧ cs ≤ L.csH) ∧ ((L.ssL : ℝ) ≤ ss ∧ ss ≤ L.ssH) ∧
  ((L.zL : ℝ) ≤ 1 / (2 * (L.v : ℝ) * sinh (1 / (L.v : ℝ))) ∧
    1 / (2 * (L.v : ℝ) * sinh (1 / (L.v : ℝ))) ≤ L.zH)

def cellYlo (L : LobeC) (t0 t1 : ℚ) : ℚ :=
  rdn (-(max (max (Sq t0) (Sq t1) * L.soH) (max (Sq t0) (Sq t1) * L.soL)) / L.v)
def cellYhi (L : LobeC) (t0 t1 : ℚ) : ℚ :=
  rup (-(min (min (Sq t0) (Sq t1) * L.soH) (min (Sq t0) (Sq t1) * L.soL)) / L.v)
def cellXlo (L : LobeC) (t0 t1 : ℚ) : ℚ := rdn (min |Cq t0| |Cq t1| * L.coL / L.v)
def cellXhi (L : LobeC) (t0 t1 : ℚ) : ℚ := rup (max |Cq t0| |Cq t1| * L.coH / L.v)
def cellWlo (L : LobeC) (t0 t1 : ℚ) : ℚ :=
  mulLo (min (Cq t0) (Cq t1)) (max (Cq t0) (Cq t1)) L.csL L.csH +
    mulLo (min (Sq t0) (Sq t1)) (max (Sq t0) (Sq t1)) L.ssL L.ssH
def cellWhi (L : LobeC) (t0 t1 : ℚ) : ℚ :=
  mulHi (min (Cq t0) (Cq t1)) (max (Cq t0) (Cq t1)) L.csL L.csH +
    mulHi (min (Sq t0) (Sq t1)) (max (Sq t0) (Sq t1)) L.ssL L.ssH

def cellLo (L : LobeC) (t0 t1 : ℚ) : ℚ :=
  if cellWlo L t0 t1 ≤ 0 then 0 else
    rdn (expLo (cellYlo L t0 t1) * i0Lo (cellXlo L t0 t1) * L.zL * cellWlo L t0 t1 *
      min (Jq t0) (Jq t1))

def cellHi (L : LobeC) (t0 t1 : ℚ) : ℚ :=
  if cellWhi L t0 t1 ≤ 0 then 0 else
    rup (expHi (cellYhi L t0 t1) * i0Hi (cellXhi L t0 t1) * L.zH * cellWhi L t0 t1 *
      max (Jq t0) (Jq t1))

def cellOK (L : LobeC) (t0 t1 : ℚ) : Bool :=
  piece t0 t1 && decide (|cellYlo L t0 t1| ≤ 8) && decide (|cellYhi L t0 t1| ≤ 8) &&
    decide (cellXhi L t0 t1 ^ 2 / 4 ≤ 220)

lemma expLo_nonneg (q : ℚ) : 0 ≤ expLo q := by
  unfold expLo
  exact (sqLo_le (sqLo_le (sqLo_le (le_max_right _ _) le_rfl).1 le_rfl).1 le_rfl).1

lemma i0Sum_nonneg (x : ℚ) : 0 ≤ i0Sum x := by
  unfold i0Sum i0Term; positivity

lemma i0Lo_nonneg (x : ℚ) : 0 ≤ i0Lo x := rdn_nonneg (i0Sum_nonneg x)

lemma expHi_nonneg (q : ℚ) : 0 ≤ expHi q := by
  unfold expHi sqHi
  exact le_trans (mul_self_nonneg _) (le_rup _)

lemma i0Hi_nonneg (x : ℚ) : 0 ≤ i0Hi x := by
  unfold i0Hi
  refine le_trans ?_ (le_rup _)
  have := i0Sum_nonneg x
  have : 0 ≤ i0Term x 20 := by unfold i0Term; positivity
  linarith

lemma Jq_pos (t : ℚ) : 0 < Jq t := by unfold Jq; positivity

lemma hairMp_eq (v si ci so co : ℝ) :
    hairMp v si ci so co =
      exp (-(si * so) / v) * hairBesselI0 (ci * co / v) * (1 / (2 * v * sinh (1 / v))) := by
  unfold hairMp; ring

/-- Real enclosures of the cell's ingredients. -/
lemma cell_ingredients (L : LobeC) {so co cs ss : ℝ} (hL : L.Encl so co cs ss) {t0 t1 : ℚ}
    (hok : cellOK L t0 t1 = true) {t : ℝ} (ht : (t0 : ℝ) ≤ t ∧ t ≤ t1) :
    let v : ℝ := L.v
    ((expLo (cellYlo L t0 t1) : ℚ) : ℝ) ≤ exp (-(halfS t * so) / v) ∧
    exp (-(halfS t * so) / v) ≤ ((expHi (cellYhi L t0 t1) : ℚ) : ℝ) ∧
    ((i0Lo (cellXlo L t0 t1) : ℚ) : ℝ) ≤ hairBesselI0 (halfC t * co / v) ∧
    hairBesselI0 (halfC t * co / v) ≤ ((i0Hi (cellXhi L t0 t1) : ℚ) : ℝ) ∧
    ((cellWlo L t0 t1 : ℚ) : ℝ) ≤ halfC t * cs + halfS t * ss ∧
    halfC t * cs + halfS t * ss ≤ ((cellWhi L t0 t1 : ℚ) : ℝ) ∧
    ((min (Jq t0) (Jq t1) : ℚ) : ℝ) ≤ halfJ t ∧ halfJ t ≤ ((max (Jq t0) (Jq t1) : ℚ) : ℝ) := by
  intro v
  obtain ⟨hv, hso0, hco0, _, hso, hco, hcs, hss, _⟩ := hL
  unfold cellOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hp, hyl8⟩, hyh8⟩, hx220⟩ := hok
  obtain ⟨hS, hC, hA, hJ⟩ := piece_between hp ht
  simp only [← Sq_cast, ← Cq_cast, ← Jq_cast] at hS hC hA hJ
  have hvpos : (0 : ℝ) < v := by simp only [v]; exact_mod_cast hv
  set Sl : ℚ := min (Sq t0) (Sq t1)
  set Su : ℚ := max (Sq t0) (Sq t1)
  have hSl : (Sl : ℝ) ≤ halfS t := by simp only [Sl]; push_cast; exact hS.1
  have hSu : halfS t ≤ (Su : ℝ) := by simp only [Su]; push_cast; exact hS.2
  -- exponent
  have hso0' : (0 : ℝ) < so := lt_of_lt_of_le (by exact_mod_cast hso0) hso.1
  have hprod_hi : halfS t * so ≤ ((max (Su * L.soH) (Su * L.soL) : ℚ) : ℝ) := by
    have h1 : halfS t * so ≤ (Su : ℝ) * so := mul_le_mul_of_nonneg_right hSu hso0'.le
    have h2 := (mul_between (y := (Su : ℝ)) hso.1 hso.2).2
    push_cast
    rw [mul_comm so] at h2
    calc halfS t * so ≤ (Su : ℝ) * so := h1
      _ ≤ _ := by
        refine h2.trans ?_
        simp only [mul_comm ((L.soL : ℚ) : ℝ), mul_comm ((L.soH : ℚ) : ℝ)]
        rw [max_comm]
  have hprod_lo : ((min (Sl * L.soH) (Sl * L.soL) : ℚ) : ℝ) ≤ halfS t * so := by
    have h1 : (Sl : ℝ) * so ≤ halfS t * so := mul_le_mul_of_nonneg_right hSl hso0'.le
    have h2 := (mul_between (y := (Sl : ℝ)) hso.1 hso.2).1
    push_cast
    rw [mul_comm so] at h2
    refine le_trans ?_ h1
    refine le_trans ?_ h2
    simp only [mul_comm ((L.soL : ℚ) : ℝ), mul_comm ((L.soH : ℚ) : ℝ)]
    rw [min_comm]
  have hylo : ((cellYlo L t0 t1 : ℚ) : ℝ) ≤ -(halfS t * so) / v := by
    unfold cellYlo
    refine (rdn_le_real _).trans ?_
    push_cast
    rw [div_le_div_iff_of_pos_right hvpos]
    simp only [Su] at hprod_hi
    push_cast at hprod_hi
    linarith
  have hyhi : -(halfS t * so) / v ≤ ((cellYhi L t0 t1 : ℚ) : ℝ) := by
    unfold cellYhi
    refine le_trans ?_ (le_rup_real _)
    push_cast
    rw [div_le_div_iff_of_pos_right hvpos]
    simp only [Sl] at hprod_lo
    push_cast at hprod_lo
    linarith
  have hyl8' : |((cellYlo L t0 t1 : ℚ) : ℝ)| ≤ 8 := by exact_mod_cast hyl8
  have hyh8' : |((cellYhi L t0 t1 : ℚ) : ℝ)| ≤ 8 := by exact_mod_cast hyh8
  -- Bessel argument
  have hco0' : (0 : ℝ) ≤ co := le_trans (by exact_mod_cast hco0) hco.1
  have habsx : |halfC t * co / v| = |halfC t| * co / v := by
    rw [abs_div, abs_mul, abs_of_nonneg hco0', abs_of_pos hvpos]
  have hxlo0 : 0 ≤ cellXlo L t0 t1 := by
    unfold cellXlo; apply rdn_nonneg
    apply div_nonneg (mul_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hco0) hv.le
  have hxlo : |((cellXlo L t0 t1 : ℚ) : ℝ)| ≤ |halfC t * co / v| := by
    rw [abs_of_nonneg (by exact_mod_cast hxlo0), habsx]
    unfold cellXlo
    refine (rdn_le_real _).trans ?_
    push_cast
    rw [div_le_div_iff_of_pos_right hvpos]
    exact mul_le_mul hA.1 hco.1 (by exact_mod_cast hco0) (abs_nonneg _)
  have hxhi : |halfC t * co / v| ≤ |((cellXhi L t0 t1 : ℚ) : ℝ)| := by
    rw [habsx]
    refine le_trans ?_ (le_abs_self _)
    unfold cellXhi
    refine le_trans ?_ (le_rup_real _)
    push_cast
    rw [div_le_div_iff_of_pos_right hvpos]
    exact mul_le_mul hA.2 hco.2 hco0' (le_trans (abs_nonneg _) hA.2)
  have hx220' : ((cellXhi L t0 t1 : ℚ) : ℝ) ^ 2 / 4 ≤ 220 := by exact_mod_cast hx220
  have hC' : ((min (Cq t0) (Cq t1) : ℚ) : ℝ) ≤ halfC t ∧ halfC t ≤ ((max (Cq t0) (Cq t1) : ℚ) : ℝ) := by
    push_cast; exact hC
  have hS' : ((min (Sq t0) (Sq t1) : ℚ) : ℝ) ≤ halfS t ∧ halfS t ≤ ((max (Sq t0) (Sq t1) : ℚ) : ℝ) := by
    push_cast; exact hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by push_cast; exact hJ.1, by push_cast; exact hJ.2⟩
  · exact (exp_encl hyl8').1.trans (exp_le_exp.mpr hylo)
  · exact (exp_le_exp.mpr hyhi).trans (exp_encl hyh8').2
  · exact (i0Lo_le _).trans (hairBesselI0_mono_abs hxlo)
  · exact (hairBesselI0_mono_abs hxhi).trans (le_i0Hi hx220')
  · unfold cellWlo
    rw [Rat.cast_add]
    have := (mul_mem hC' hcs).1
    have := (mul_mem hS' hss).1
    linarith
  · unfold cellWhi
    rw [Rat.cast_add]
    have := (mul_mem hC' hcs).2
    have := (mul_mem hS' hss).2
    linarith

theorem cellLo_sound (L : LobeC) {so co s : ℝ} (hL : L.Encl so co (cos s) (sin s))
    {t0 t1 : ℚ} (hok : cellOK L t0 t1 = true) {t : ℝ} (ht : (t0 : ℝ) ≤ t ∧ t ≤ t1) :
    cellLo L t0 t1 = 0 ∨ ((cellLo L t0 t1 : ℚ) : ℝ) ≤ tiltIntegrand L.v so co s t := by
  obtain ⟨hE1, _, hI1, _, hW1, _, hJ1, _⟩ := cell_ingredients L hL hok ht
  obtain ⟨_, _, _, hz0, _, _, _, _, hz1, _⟩ := hL
  unfold cellLo
  split_ifs with hw
  · left; rfl
  · right
    push Not at hw
    refine (rdn_le_real _).trans ?_
    unfold tiltIntegrand
    rw [hairMp_eq]
    push_cast
    have e0 : (0 : ℝ) ≤ ((expLo (cellYlo L t0 t1) : ℚ) : ℝ) := by exact_mod_cast expLo_nonneg _
    have i0 : (0 : ℝ) ≤ ((i0Lo (cellXlo L t0 t1) : ℚ) : ℝ) := by exact_mod_cast i0Lo_nonneg _
    have z0 : (0 : ℝ) ≤ (L.zL : ℝ) := by exact_mod_cast hz0
    have w0 : (0 : ℝ) ≤ ((cellWlo L t0 t1 : ℚ) : ℝ) := by exact_mod_cast hw.le
    have j0 : (0 : ℝ) ≤ ((min (Jq t0) (Jq t1) : ℚ) : ℝ) := by
      exact_mod_cast (le_min (Jq_pos t0).le (Jq_pos t1).le)
    push_cast at hJ1 j0
    have hZ0 : (0 : ℝ) ≤ 1 / (2 * (L.v : ℝ) * sinh (1 / (L.v : ℝ))) := le_trans z0 hz1
    have hwr : 0 ≤ halfC t * cos s + halfS t * sin s := le_trans w0 hW1
    have hE0 := (exp_pos (-(halfS t * so) / L.v)).le
    have hI0 := hairBesselI0_nonneg (halfC t * co / L.v)
    gcongr

theorem cellHi_sound (L : LobeC) {so co s : ℝ} (hL : L.Encl so co (cos s) (sin s))
    {t0 t1 : ℚ} (hok : cellOK L t0 t1 = true) {t : ℝ} (ht : (t0 : ℝ) ≤ t ∧ t ≤ t1) :
    max (tiltIntegrand L.v so co s t) 0 ≤ ((cellHi L t0 t1 : ℚ) : ℝ) := by
  obtain ⟨_, hE2, _, hI2, _, hW2, _, hJ2⟩ := cell_ingredients L hL hok ht
  obtain ⟨hv, _, _, hz0, _, _, _, _, hz1⟩ := hL
  have hvpos : (0 : ℝ) < L.v := by exact_mod_cast hv
  have hM0 : 0 ≤ hairMp L.v (halfS t) (halfC t) so co := hairMp_nonneg _ _ _ _ _ hvpos
  have hJ0 : 0 ≤ halfJ t := by unfold halfJ; positivity
  unfold cellHi
  split_ifs with hw
  · rw [Rat.cast_zero]
    apply max_le _ le_rfl
    unfold tiltIntegrand
    have : halfC t * cos s + halfS t * sin s ≤ 0 := le_trans hW2 (by exact_mod_cast hw)
    have := mul_nonpos_of_nonneg_of_nonpos hM0 this
    exact mul_nonpos_of_nonpos_of_nonneg this hJ0
  · push Not at hw
    have e0 := (exp_pos (-(halfS t * so) / L.v)).le
    have i0 := hairBesselI0_nonneg (halfC t * co / L.v)
    have hZ0 : (0 : ℝ) ≤ 1 / (2 * (L.v : ℝ) * sinh (1 / (L.v : ℝ))) := by
      have : 0 < sinh (1 / (L.v : ℝ)) := Real.sinh_pos_iff.mpr (by positivity)
      positivity
    have hP : (0 : ℝ) ≤ ((expHi (cellYhi L t0 t1) : ℚ) : ℝ) * ((i0Hi (cellXhi L t0 t1) : ℚ) : ℝ) *
        (L.zH : ℝ) * ((cellWhi L t0 t1 : ℚ) : ℝ) * ((max (Jq t0) (Jq t1) : ℚ) : ℝ) := by
      have : (0 : ℝ) ≤ ((expHi (cellYhi L t0 t1) : ℚ) : ℝ) := by exact_mod_cast expHi_nonneg _
      have : (0 : ℝ) ≤ ((i0Hi (cellXhi L t0 t1) : ℚ) : ℝ) := by exact_mod_cast i0Hi_nonneg _
      have : (0 : ℝ) ≤ (L.zH : ℝ) := le_trans hZ0 hz1.2
      have : (0 : ℝ) ≤ ((cellWhi L t0 t1 : ℚ) : ℝ) := by exact_mod_cast hw.le
      have : (0 : ℝ) ≤ ((max (Jq t0) (Jq t1) : ℚ) : ℝ) := le_trans hJ0 hJ2
      positivity
    refine le_trans ?_ (le_rup_real _)
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul]
    apply max_le _ hP
    unfold tiltIntegrand
    rw [hairMp_eq]
    have eH : (0 : ℝ) ≤ ((expHi (cellYhi L t0 t1) : ℚ) : ℝ) := by exact_mod_cast expHi_nonneg _
    have iH : (0 : ℝ) ≤ ((i0Hi (cellXhi L t0 t1) : ℚ) : ℝ) := by exact_mod_cast i0Hi_nonneg _
    have zH : (0 : ℝ) ≤ (L.zH : ℝ) := le_trans hZ0 hz1.2
    have wH : (0 : ℝ) ≤ ((cellWhi L t0 t1 : ℚ) : ℝ) := by exact_mod_cast hw.le
    rcases le_total (halfC t * cos s + halfS t * sin s) 0 with hw0 | hw0
    · have : exp (-(halfS t * so) / L.v) * hairBesselI0 (halfC t * co / L.v) *
          (1 / (2 * L.v * sinh (1 / L.v))) * (halfC t * cos s + halfS t * sin s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hw0
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg this hJ0) hP
    · apply mul_le_mul _ hJ2 hJ0 (by positivity)
      apply mul_le_mul _ hW2 hw0 (by positivity)
      apply mul_le_mul _ hz1.2 hZ0 (by positivity)
      exact mul_le_mul hE2 hI2 i0 eH

end HairSpec.TiltQ
