import HairSpec.I0RiccatiInit
import Mathlib

/-!
# Rational enclosures for kernel-checked quadrature

Computable `ℚ` lower/upper bounds for `exp` and `I₀` with soundness theorems, used
by `TiltFurnace` to certify a Riemann enclosure by `decide +kernel` (kernel `Nat`/`Int`
arithmetic; no `native_decide`). Values are rounded outward to the grid `2⁻⁴⁸` to keep
numerators small.
-/

namespace HairSpec.TiltQ

open Real

/-- Rounding grid. -/
def D : ℚ := 2 ^ 48

/-- Round down / up to the grid. -/
def rdn (q : ℚ) : ℚ := (⌊q * D⌋ : ℚ) / D
def rup (q : ℚ) : ℚ := (⌈q * D⌉ : ℚ) / D

lemma D_pos : (0 : ℚ) < D := by unfold D; norm_num

lemma rdn_le (q : ℚ) : rdn q ≤ q := by
  unfold rdn
  rw [div_le_iff₀ D_pos]
  exact Int.floor_le _

lemma le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup
  rw [le_div_iff₀ D_pos]
  exact Int.le_ceil _

lemma rdn_nonneg {q : ℚ} (hq : 0 ≤ q) : 0 ≤ rdn q := by
  unfold rdn
  apply div_nonneg _ D_pos.le
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hq D_pos.le)

lemma rdn_le_real (q : ℚ) : ((rdn q : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast rdn_le q
lemma le_rup_real (q : ℚ) : (q : ℝ) ≤ ((rup q : ℚ) : ℝ) := by exact_mod_cast le_rup q

/-! ## exp -/

def expPoly (r : ℚ) (n : ℕ) : ℚ := ∑ m ∈ Finset.range n, r ^ m / (m.factorial : ℚ)

def expErr (r : ℚ) (n : ℕ) : ℚ := |r| ^ n * ((n.succ : ℚ) / ((n.factorial : ℚ) * n))

def expLoR (r : ℚ) : ℚ := max (rdn (expPoly r 16 - expErr r 16)) 0
def expHiR (r : ℚ) : ℚ := rup (expPoly r 16 + expErr r 16)

lemma expPoly_cast (r : ℚ) (n : ℕ) :
    ((expPoly r n : ℚ) : ℝ) = ∑ m ∈ Finset.range n, (r : ℝ) ^ m / m.factorial := by
  unfold expPoly; push_cast; rfl

lemma expErr_cast (r : ℚ) (n : ℕ) :
    ((expErr r n : ℚ) : ℝ) = |(r : ℝ)| ^ n * (n.succ / (n.factorial * n)) := by
  unfold expErr; push_cast; rfl

lemma expR_encl {r : ℚ} (hr : |(r : ℝ)| ≤ 1) :
    ((expLoR r : ℚ) : ℝ) ≤ exp r ∧ exp r ≤ ((expHiR r : ℚ) : ℝ) := by
  have h := Real.exp_bound hr (n := 16) (by norm_num)
  rw [← expPoly_cast, ← expErr_cast] at h
  rw [abs_le] at h
  constructor
  · unfold expLoR
    push_cast
    apply max_le
    · have := rdn_le_real (expPoly r 16 - expErr r 16)
      push_cast at this
      linarith [h.1]
    · exact (exp_pos _).le
  · unfold expHiR
    have := le_rup_real (expPoly r 16 + expErr r 16)
    push_cast at this
    linarith [h.2]

def sqLo (x : ℚ) : ℚ := rdn (x * x)
def sqHi (x : ℚ) : ℚ := rup (x * x)

lemma sqLo_le {a : ℚ} {e : ℝ} (ha : 0 ≤ a) (hae : (a : ℝ) ≤ e) :
    0 ≤ sqLo a ∧ ((sqLo a : ℚ) : ℝ) ≤ e ^ 2 := by
  refine ⟨rdn_nonneg (mul_nonneg ha ha), ?_⟩
  have h1 := rdn_le_real (a * a)
  push_cast at h1
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  unfold sqLo
  nlinarith

lemma le_sqHi {b : ℚ} {e : ℝ} (he : 0 ≤ e) (heb : e ≤ (b : ℝ)) :
    e ^ 2 ≤ ((sqHi b : ℚ) : ℝ) := by
  have h1 := le_rup_real (b * b)
  push_cast at h1
  unfold sqHi
  nlinarith

def expLo (q : ℚ) : ℚ := sqLo (sqLo (sqLo (expLoR (q / 8))))
def expHi (q : ℚ) : ℚ := sqHi (sqHi (sqHi (expHiR (q / 8))))

lemma exp_eight (x : ℝ) : exp x = ((exp (x / 8) ^ 2) ^ 2) ^ 2 := by
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul]; congr 1; push_cast; ring

/-- **exp enclosure** for `|q| ≤ 8`. -/
theorem exp_encl {q : ℚ} (hq : |(q : ℝ)| ≤ 8) :
    ((expLo q : ℚ) : ℝ) ≤ exp q ∧ exp q ≤ ((expHi q : ℚ) : ℝ) := by
  have hr : |((q / 8 : ℚ) : ℝ)| ≤ 1 := by
    push_cast; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  obtain ⟨hl, hh⟩ := expR_encl hr
  have hq8 : ((q / 8 : ℚ) : ℝ) = (q : ℝ) / 8 := by push_cast; ring
  rw [hq8] at hl hh
  rw [exp_eight]
  have h0 : 0 ≤ expLoR (q / 8) := le_max_right _ _
  constructor
  · obtain ⟨a1, b1⟩ := sqLo_le h0 hl
    obtain ⟨a2, b2⟩ := sqLo_le a1 b1
    obtain ⟨_, b3⟩ := sqLo_le a2 b2
    exact b3
  · have e0 := (exp_pos ((q : ℝ) / 8)).le
    have c1 := le_sqHi e0 hh
    have c2 := le_sqHi (by positivity) c1
    exact le_sqHi (by positivity) c2

/-! ## I₀ -/

def i0Term (x : ℚ) (n : ℕ) : ℚ := (x ^ 2 / 4) ^ n / (n.factorial : ℚ) ^ 2

def i0Sum (x : ℚ) : ℚ := ∑ n ∈ Finset.range 20, i0Term x n

def i0Lo (x : ℚ) : ℚ := rdn (i0Sum x)
def i0Hi (x : ℚ) : ℚ := rup (i0Sum x + 2 * i0Term x 20)

lemma i0Term_cast (x : ℚ) (n : ℕ) : ((i0Term x n : ℚ) : ℝ) = besselI0Term x n := by
  unfold i0Term besselI0Term; push_cast; rfl

lemma i0Sum_cast (x : ℚ) :
    ((i0Sum x : ℚ) : ℝ) = ∑ n ∈ Finset.range 20, besselI0Term x n := by
  unfold i0Sum; push_cast; simp only [i0Term_cast]

theorem i0Lo_le (x : ℚ) : ((i0Lo x : ℚ) : ℝ) ≤ hairBesselI0 x := by
  unfold i0Lo hairBesselI0
  refine (rdn_le_real _).trans ?_
  rw [i0Sum_cast]
  exact (besselI0Term_summable _).sum_le_tsum _ (fun n _ => besselI0Term_nonneg _ n)

theorem le_i0Hi {x : ℚ} (hx : (x : ℝ) ^ 2 / 4 ≤ 220) :
    hairBesselI0 x ≤ ((i0Hi x : ℚ) : ℝ) := by
  unfold i0Hi hairBesselI0
  refine le_trans ?_ (le_rup_real _)
  have h := tsum_le_partial_add_tail (besselI0Term_nonneg (x : ℝ)) (besselI0Term_summable _) 20
    (c := 1 / 2) (by norm_num) (by norm_num) (by
      intro n hn
      unfold besselI0Term
      have hf : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
        push_cast [Nat.factorial_succ]; ring
      rw [hf, pow_succ]
      have hfp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
      have hq : 0 ≤ (x : ℝ) ^ 2 / 4 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have key : (x : ℝ) ^ 2 / 4 ≤ 1 / 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hp : 0 ≤ ((x : ℝ) ^ 2 / 4) ^ n := by positivity
      calc ((x : ℝ) ^ 2 / 4) ^ n * ((x : ℝ) ^ 2 / 4)
          ≤ ((x : ℝ) ^ 2 / 4) ^ n * (1 / 2 * ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left key hp
        _ = 1 / 2 * (((x : ℝ) ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2) *
              (((n : ℝ) + 1) * n.factorial) ^ 2 := by
            field_simp)
  push_cast
  rw [i0Sum_cast, i0Term_cast]
  have : besselI0Term (x : ℝ) 20 / (1 - 1 / 2) = 2 * besselI0Term (x : ℝ) 20 := by ring
  linarith

end HairSpec.TiltQ
