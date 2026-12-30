import MtlxSpec.Extension.LightBsdfFilmPrepare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! EXT-SUPPORT: EXT-004 — critical incidence and small optical turns. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Scaled evanescent sine. -/
noncomputable def scaled (x : ℝ) := (1-exp (-2*x))/(1+exp (-2*x))

theorem scaled_error {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    |x-scaled x| ≤ 6*x^3 := by
  have h := Real.exp_bound (x := -2*x) (by rw [abs_le]; constructor <;> linarith)
    (n := 3) (by decide)
  rw [abs_of_nonpos (by linarith : -2*x ≤ 0)] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [← neg_mul] at h
  have hh : |exp (-2*x) - (1-2*x+2*x^2)| ≤ 2*x^3 := by
    rw [abs_le] at *
    constructor <;> linarith [h.1,h.2,pow_nonneg hx 3]
  have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+x)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 1+x), ← abs_mul] at hm
  rw [abs_of_nonneg (by positivity : 0 ≤ 1+x)] at hm
  unfold scaled
  rw [sub_div' (show 1+exp (-2*x) ≠ 0 by positivity),abs_div,
    abs_of_pos (by positivity : 0 < 1+exp (-2*x)),div_le_iff₀ (by positivity)]
  rw [abs_le] at hm ⊢
  constructor <;> linarith [mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg hx 3),
    mul_nonneg (pow_nonneg hx 3) (exp_pos (-2*x)).le, pow_nonneg hx 3]

theorem small_cos {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : |1-cos x| ≤ x^2 := by
  have h := Real.cos_bound (x := x) (by rw [abs_of_nonneg hx]; linarith)
  rw [abs_of_nonneg hx,abs_le] at h
  have h2 : x^2 ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg x), h.1,h.2]

/-- The cancellation by q makes the estimate uniform down to the
critical limit. At q = 0 the exact continuous extension is k. -/
theorem small_ratio (ev : Bool) {k q : ℝ} (hk : 0 ≤ k) (hq : 0 < q)
    (hu : k*q ≤ 1/2) :
    |k - (if ev then scaled (k*q) else sin (k*q))/q| ≤ 6*k*(k*q)^2 := by
  have hx := mul_nonneg hk hq.le
  have h : |k*q - (if ev then scaled (k*q) else sin (k*q))| ≤ 6*(k*q)^3 := by
    split
    · exact scaled_error hx hu
    have hs := Real.abs_sub_sin_le (k*q)
    rw [abs_of_nonneg hx] at hs
    linarith [pow_nonneg hx 3]
  rw [sub_div' hq.ne',abs_div,abs_of_pos hq,div_le_iff₀ hq]
  exact h.trans_eq (by ring)

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Enlarge the linear
coefficient by the truncation error using an upper bound on phase. -/
def linearV (v : B) (p : ℚ) : B := ⟨v.v,v.e + 6*(|v.v|+v.e)*p^2⟩

theorem linearV_ok {v : B} {p : ℚ} {k q : ℝ} (hv : v.covers k)
    (hk : 0 ≤ k) (hq : 0 < q) (hp : k*q ≤ p) (hu : (p:ℝ) ≤ 1/2) (ev : Bool) :
    (linearV v p).covers ((if ev then scaled (k*q) else sin (k*q))/q) := by
  have h : k ≤ |(v.v:ℝ)| + v.e := by linarith [(abs_le.mp hv).1, le_abs_self (v.v:ℝ)]
  unfold linearV B.covers
  dsimp
  push_cast
  refine (abs_sub_le _ k _).trans (add_le_add hv ((small_ratio ev hk hq (hp.trans hu)).trans ?_))
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (mul_nonneg hk hq.le) hp 2)
    (sq_nonneg _) (by linarith)

/-- SPEC: LightRT lightbsdf.h lb_stack_power. For positive incidence
and zero extinction at unequal indices, compare the rounded squared index and tangent
directly. An ambiguous comparison must also cover the other branch. -/
def tir32 (n2 t power : B) : B :=
  if n2.v ≤ t.v then ⟨1, if n2.v+n2.e ≤ t.v-t.e then 0 else 1⟩
  else ⟨power.v, if t.v+t.e < n2.v-n2.e then power.e else max power.e |power.v-1|⟩

theorem tir32_ok {n t p : B} {N T R : ℝ} (hn : n.covers N) (ht : t.covers T)
    (hr : R ∈ Set.Icc (0:ℝ) 1) (hp : T < N → p.covers R) :
    (tir32 n t p).covers (if N ≤ T then 1 else R) := by
  have h1 := abs_le.mp hn
  have h2 := abs_le.mp ht
  unfold tir32
  split
  · simp only [B.covers,Rat.cast_one]
    by_cases h : n.v+n.e ≤ t.v-t.e
    · rw [ite_eq_left h]
      have hh := (Rat.cast_le (K := ℝ)).2 h
      push_cast at hh
      rw [ite_eq_left (by linarith : N ≤ T)]
      simp
    rw [ite_eq_right h,Rat.cast_one, abs_le]
    split <;> constructor <;> linarith [hr.1,hr.2]
  · simp only [B.covers]
    by_cases h : t.v+t.e < n.v-n.e
    · rw [ite_eq_left h]
      have hh := (Rat.cast_lt (K := ℝ)).2 h
      push_cast at hh
      have hl : T < N := by linarith
      rw [ite_eq_right hl.not_ge]
      exact hp hl
    rw [ite_eq_right h,Rat.cast_max]
    split
    · exact le_max_of_le_right (by push_cast; exact le_rfl)
    next h => exact le_max_of_le_left (hp (lt_of_not_ge h))

/-- A matched stack at grazing can lose its positive exit radicand. -/
theorem legacy_matched_guard :
    let c : ℚ := 1/2^14
    let n := point 1
    let t := tangent32 n (point c)
    1-c*c < 1 ∧ t.v = 1 ∧ (tir32 (n.mul n) t (point 0)).v = 1 ∧
      (tir32 (n.mul n) t (point 0)).e = 1 := by
  decide +kernel

theorem matched_power (c : ℝ) (hc : 0 < c) :
    Stack.reflectance ⟨1,0,0,1⟩ c c 0 = 0 := by
  have h : 0 < (c+c)^2 := by positivity
  simp [Stack.reflectance,Stack.terminal,h]

/-- A 10⁻⁵ computed turn with up to 10⁻⁶ turn uncertainty
still gives a phase below 10⁻⁴ radians. -/
theorem small_phase {turn : B} {T : ℝ} (ht : turn.covers T) (hp : 0 ≤ T)
    (hs : turn.v ≤ MtlxSpec.LightBsdf.round32 (1/100000))
    (he : turn.e ≤ 1/1000000) : 2*π*T ≤ 1/10000 := by
  have hh : MtlxSpec.LightBsdf.round32 (1/100000) ≤ 1/100000 := by decide +kernel
  have hv : (turn.v:ℝ) ≤ 1/100000 := by simpa using (Rat.cast_le (K := ℝ)).2 (hs.trans hh)
  have hd : (turn.e:ℝ) ≤ 1/1000000 := by simpa using (Rat.cast_le (K := ℝ)).2 he
  linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_right pi_lt_four.le hp]

/-- SPEC: LightRT lightbsdf.h lb_stack_power. For equal prepared indices
the lossless normal wave is the incident normal component. -/
def matchedQ2 (n c : B) := (n.mul c).mul (n.mul c)

theorem matchedQ2_ok {n c : B} {N C : ℝ} (hn : n.covers N) (hc : c.covers C) :
    (matchedQ2 n c).covers (N*N-N*N*(1-C*C)) := by
  rw [show N*N-N*N*(1-C*C) = N*C*(N*C) by ring]
  exact (hn.mul hc).mul (hn.mul hc)

theorem matchedRoot_ok {n c : B} {N C : ℝ} (hn : n.covers N) (hc : c.covers C)
    (hp : 0 < N) (hv : 0 < C) :
    0 < N*N-N*N*(1-C*C) ∧
    (n.mul c).covers (Real.sqrt (N*N-N*N*(1-C*C))) := by
  rw [show N*N-N*N*(1-C*C) = (N*C)^2 by ring, Real.sqrt_sq (by positivity)]
  exact ⟨by positivity, hn.mul hc⟩

theorem corrected_matched_guard :
    let c := point (1/2^14)
    let n := point 1
    (matchedQ2 n c).v = 1/2^28 ∧
    (stack32 n (point 0) (point 0) n (n.mul c) (n.mul c) (point 0)).v = 0 := by
  decide +kernel

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Preserve the difference
between nearby indices before adding the incident normal component. -/
def grazingQ2 (n i c : B) :=
  ((n.sub i).mul (n.add i)).add (matchedQ2 i c)

theorem grazingQ2_ok {n i c : B} {N I C : ℝ}
    (hn : n.covers N) (hi : i.covers I) (hc : c.covers C) :
    (grazingQ2 n i c).covers (N*N-I*I*(1-C*C)) := by
  rw [show N*N-I*I*(1-C*C) = (N-I)*(N+I)+(I*I-I*I*(1-C*C)) by ring]
  exact ((hn.sub hi).mul (hn.add hi)).add (matchedQ2_ok hi hc)

theorem grazingExit_ok {n i c p : B} {N I C R : ℝ}
    (hn : n.covers N) (hi : i.covers I) (hc : c.covers C)
    (hr : R ∈ Set.Icc (0:ℝ) 1) (hp : I*I*(1-C*C) < N*N → p.covers R) :
    (tir32 (grazingQ2 n i c) (point 0) p).covers
      (if N*N ≤ I*I*(1-C*C) then 1 else R) := by
  have hz : (point 0).covers 0 := by simp [point,B.covers]
  simpa only [sub_nonpos] using tir32_ok (grazingQ2_ok hn hi hc) hz hr
    (fun h => hp (sub_pos.mp h))

/-- Adjacent binary32 indices. The old comparison lost both signs.
The new enclosures lie strictly on opposite sides of zero. -/
theorem adjacent_indices :
    let i := point (1+1/2^23)
    let n := point 1
    let lo := point (31/65536)
    let hi := point (33/65536)
    let x := grazingQ2 n i lo
    let y := grazingQ2 n i hi
    (tangent32 i lo).v = 1 ∧ (tangent32 i hi).v = 1 ∧
      x.v+x.e < 0 ∧ 0 < y.v-y.e := by
  decide +kernel

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Real part of the
substrate radicand, preserving the operation order of both branches. -/
def stackRe (n k i c : B) : B :=
  if c.v ≤ 1/2 then (grazingQ2 n i c).sub (k.mul k)
  else (er32 n k).sub (tangent32 i c)

theorem stackRe_ok {n k i c : B} {N K I C : ℝ} (hn : n.covers N)
    (hk : k.covers K) (hi : i.covers I) (hc : c.covers C) :
    (stackRe n k i c).covers (N*N-K*K-I*I*(1-C*C)) := by
  unfold stackRe
  split
  · rw [show N*N-K*K-I*I*(1-C*C) = N*N-I*I*(1-C*C)-K*K by ring]
    exact (grazingQ2_ok hn hi hc).sub (hk.mul hk)
  exact ((hn.mul hn).sub (hk.mul hk)).sub (tangent32_ok hi hc)

theorem stackWave_ok {n k i c : B} {N K I C : ℝ} (hn : n.covers N)
    (hk : k.covers K) (hi : i.covers I) (hc : c.covers C)
    (pn : 0 ≤ N) (pk : 0 ≤ K) (e : ℚ)
    (check : let a := stackRe n k i c
             let b := ei32 n k
             waveCheck a b (wave32 a b).1 (wave32 a b).2 e) :
    let r := wave32 (stackRe n k i c) (ei32 n k)
    let z := passiveNormalWave N K (I*I*(1-C*C))
    (B.mk r.1 e).covers z.re ∧ (B.mk r.2 e).covers z.im := by
  have h2 : (point 2).covers 2 := by norm_num [B.covers,point]
  exact waveCheck_covers pn pk (stackRe_ok hn hk hi hc) ((h2.mul hn).mul hk) check

end MtlxSpec.Extension.LightBsdfFilm.F32
