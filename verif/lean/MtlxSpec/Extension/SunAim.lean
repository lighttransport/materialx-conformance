import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Where the sun's particles aim

LightRT `examples/spectral_pt` picks the triangle a sun particle aims at from a table weighted by
the area each caster shows the sun (`host_sun_cdf`, `spt_host.c`; the sun branch of
`spt_light_start`). A triangle of zero weight is never aimed at, so the estimate is unbiased only
if every triangle the sun can light has positive weight.

Proved here, over the reals:
* a face met from its front by some direction of the sun's disc (half angle `θ ≤ π/2`) has
  `n · s > -sin θ`, so closed glass may be taken one sided (`front_reachable`, `oneSided_pos`);
* a face met from either side has positive two-sided weight (`twoSided_pos`);
* a particle weighted by the inverse probability of its triangle is unbiased, given that support
  (`estimator`);
* the binary search over the cumulative table returns the first index that reaches the draw
  (`find_spec`), so triangle `k + 1` is picked on an interval of length `C (k+1) - C k`
  (`find_eq_iff`, `find_measure`).

Not covered: binary32 (a share below the spacing of the table's entries rounds to probability
zero), the area factor of `spt_surf`, the closedness check that selects one-sided weights, and
the rays.
-/

namespace MtlxSpec.Extension.SunAim

open Real MeasureTheory
open scoped RealInnerProductSpace

section support
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `n` the face's normal, `s` the sun's centre, `d` a direction of its disc (toward the sun). A
face that `d` meets from the front is within the disc's radius of facing the sun. -/
theorem front_reachable {n s d : E} {θ : ℝ} (hn : ‖n‖ = 1) (hs : ‖s‖ = 1) (hd : ‖d‖ = 1)
    (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hcone : cos θ ≤ ⟪d, s⟫) (hfront : 0 < ⟪n, d⟫) :
    -sin θ < ⟪n, s⟫ := by
  by_contra h
  rw [not_lt] at h
  set c := ⟪n, s⟫ with hc
  set a := ⟪d, s⟫ with ha
  have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hss : ⟪s, s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hs]; norm_num
  have hinner : ⟪n - c • s, d - a • s⟫ = ⟪n, d⟫ - c * a := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hss]
    rw [real_inner_comm d s, ← ha, ← hc]; ring
  have hperp : ∀ v : E, ‖v‖ = 1 → ‖v - ⟪v, s⟫ • s‖ ^ 2 = 1 - ⟪v, s⟫ ^ 2 := by
    intro v hv
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hv, hs, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have hcs := abs_real_inner_le_norm (n - c • s) (d - a • s)
  have hsq : (⟪n, d⟫ - c * a) ^ 2 ≤ (1 - c ^ 2) * (1 - a ^ 2) := by
    rw [← hinner, ← hperp n hn, ← hperp d hd, ← mul_pow, ← sq_abs, ← hc, ← ha]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hprod : sin θ * cos θ ≤ -c * a := mul_le_mul (by linarith) hcone hcos (by linarith)
  have hpos : 0 ≤ -c * a := le_trans (mul_nonneg hsin hcos) hprod
  have h2 : (-c * a) ^ 2 < (⟪n, d⟫ - c * a) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) hpos two_ne_zero
  have hc2 : sin θ ^ 2 ≤ c ^ 2 := by
    have := pow_le_pow_left₀ hsin (show sin θ ≤ -c by linarith) 2
    simpa using this
  have ha2 : cos θ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hcos hcone 2
  nlinarith [sin_sq_add_cos_sq θ]

end support

/-- `host_sun_cdf`'s weight of a face of area `A` with `c = n · s` (two sided: `|n · s|`), for a
disc of radius sine `st`. -/
noncomputable def weight (A c st : ℝ) : ℝ := if -st < c then A * max (max c st) (1 / 1000) else 0

theorem weight_nonneg {A c st : ℝ} (hA : 0 ≤ A) : 0 ≤ weight A c st := by
  unfold weight
  split_ifs
  · exact mul_nonneg hA (le_trans (by norm_num) (le_max_right _ _))
  · rfl

theorem weight_pos {A c st : ℝ} (hA : 0 < A) (h : -st < c) : 0 < weight A c st := by
  rw [weight, ite_eq_left h]
  exact mul_pos hA (lt_of_lt_of_le (by norm_num) (le_max_right _ _))

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem oneSided_pos {n s d : E} {θ A : ℝ} (hA : 0 < A) (hn : ‖n‖ = 1) (hs : ‖s‖ = 1)
    (hd : ‖d‖ = 1) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hcone : cos θ ≤ ⟪d, s⟫) (hfront : 0 < ⟪n, d⟫) :
    0 < weight A ⟪n, s⟫ (sin θ) :=
  weight_pos hA (front_reachable hn hs hd h0 h1 hcone hfront)

theorem twoSided_pos {n s d : E} {θ A : ℝ} (hA : 0 < A) (hn : ‖n‖ = 1) (hs : ‖s‖ = 1)
    (hd : ‖d‖ = 1) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hcone : cos θ ≤ ⟪d, s⟫) (hhit : ⟪n, d⟫ ≠ 0) :
    0 < weight A |⟪n, s⟫| (sin θ) := by
  refine weight_pos hA ?_
  rcases lt_or_gt_of_ne hhit with h | h
  · have := front_reachable (n := -n) (by rwa [norm_neg]) hs hd h0 h1 hcone
      (by rw [inner_neg_left]; linarith)
    rw [inner_neg_left] at this
    exact lt_of_lt_of_le this (neg_le_abs _)
  · exact lt_of_lt_of_le (front_reachable hn hs hd h0 h1 hcone h) (le_abs_self _)

end

/-- Picking `i` with probability `w i / W` and weighting by its inverse gives the sum, if every
term that contributes has positive weight. -/
theorem estimator {ι : Type*} (t : Finset ι) (w v : ι → ℝ)
    (hsupp : ∀ i ∈ t, v i ≠ 0 → 0 < w i) (hW : 0 < ∑ i ∈ t, w i) :
    ∑ i ∈ t, (w i / ∑ j ∈ t, w j) * (v i / (w i / ∑ j ∈ t, w j)) = ∑ i ∈ t, v i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hv : v i = 0
  · simp [hv]
  · exact mul_div_cancel₀ _ (div_ne_zero (hsupp i hi hv).ne' hW.ne')

/-- `spt_cdf_find`: the binary search over the entries `lo .. hi`. -/
noncomputable def find (C : ℕ → ℝ) (u : ℝ) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    if C ((lo + hi) / 2) < u then find C u ((lo + hi) / 2 + 1) hi
    else find C u lo ((lo + hi) / 2)
  else lo
termination_by hi - lo

theorem find_spec {C : ℕ → ℝ} (hC : Monotone C) (u : ℝ) (lo hi : ℕ) (hle : lo ≤ hi)
    (hhi : u ≤ C hi) (hlo : ∀ j < lo, C j < u) :
    u ≤ C (find C u lo hi) ∧ (∀ j < find C u lo hi, C j < u) ∧ find C u lo hi ≤ hi := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [find]
    split_ifs with h hm
    · have := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi (by omega) hhi
        (fun j hj => lt_of_le_of_lt (hC (by omega)) hm) rfl
      exact this
    · have := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega)
        (not_lt.1 hm) hlo rfl
      exact ⟨this.1, this.2.1, le_trans this.2.2 (by omega)⟩
    · have : lo = hi := by omega
      exact ⟨this ▸ hhi, hlo, hle⟩

/-- Entry `k + 1` of a table of `n` entries is picked exactly on `(C k, C (k+1)]`. -/
theorem find_eq_iff {C : ℕ → ℝ} (hC : Monotone C) {u : ℝ} {n k : ℕ} (hk : k + 1 ≤ n)
    (hu : u ≤ C n) : find C u 0 n = k + 1 ↔ C k < u ∧ u ≤ C (k + 1) := by
  obtain ⟨h1, h2, -⟩ := find_spec hC u 0 n (Nat.zero_le _) hu (by simp)
  constructor
  · intro h
    exact ⟨h2 k (by omega), h ▸ h1⟩
  · rintro ⟨hlt, hle⟩
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact absurd (h2 _ h) (not_lt.2 hle)
    · exact absurd (le_trans h1 (hC (Nat.lt_succ_iff.1 h))) (not_le.2 hlt)

/-- So its probability under a uniform draw is its share of the table. -/
theorem find_measure {C : ℕ → ℝ} (hC : Monotone C) {n k : ℕ} (hk : k + 1 ≤ n) :
    volume {u : ℝ | u ≤ C n ∧ find C u 0 n = k + 1} = ENNReal.ofReal (C (k + 1) - C k) := by
  have : {u : ℝ | u ≤ C n ∧ find C u 0 n = k + 1} = Set.Ioc (C k) (C (k + 1)) := by
    ext u
    constructor
    · rintro ⟨hu, h⟩
      exact (find_eq_iff hC hk hu).1 h
    · intro h
      have hu : u ≤ C n := le_trans h.2 (hC hk)
      exact ⟨hu, (find_eq_iff hC hk hu).2 h⟩
  rw [this, Real.volume_Ioc]

end MtlxSpec.Extension.SunAim
