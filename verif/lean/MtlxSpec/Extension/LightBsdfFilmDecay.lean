import MtlxSpec.Extension.LightBsdfFilmPrepare

/-! EXT-SUPPORT: EXT-004 — validate a backend expf word against the
evanescent optical depth, independently of its implementation. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def decayPoly (d : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 16, (-d/16)^i / (Nat.factorial i : ℚ)

def decayTail : ℚ := 17 / ((Nat.factorial 16 : ℚ)*16)

theorem decay_local (d : ℚ) (hd : 0 ≤ d) (hu : d ≤ 16) :
    |Real.exp (-(d:ℝ)/16) - decayPoly d| ≤ (decayTail : ℝ) := by
  have h : |-(d:ℝ)/16| ≤ 1 := by
    have h0 : (0:ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (d:ℝ) ≤ 16 := by exact_mod_cast hu
    rw [abs_le]
    constructor <;> linarith
  unfold decayPoly decayTail
  push_cast
  have he := Real.exp_bound h (n := 16) (by decide)
  refine he.trans ?_
  have hp : |-(d:ℝ)/16|^16 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
  norm_num [Nat.factorial] at *
  linarith

def decayLo (d : ℚ) := if d ≤ 16 then (max 0 (decayPoly d - decayTail))^16 else 0
def decayHi (d : ℚ) := (decayPoly (min d 16) + decayTail)^16

theorem decay_range (d : ℚ) (hd : 0 ≤ d) :
    (decayLo d : ℝ) ≤ Real.exp (-(d:ℝ)) ∧ Real.exp (-(d:ℝ)) ≤ (decayHi d : ℝ) := by
  have hpow (x : ℚ) : Real.exp (-(x:ℝ)) = (Real.exp (-(x:ℝ)/16))^16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  constructor
  · unfold decayLo
    split
    next hu =>
      rw [hpow]
      push_cast
      apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le (Real.exp_pos _).le (by linarith [(abs_le.mp (decay_local d hd hu)).1])
    rw [Rat.cast_zero]; exact (Real.exp_pos _).le
  · have hm := decay_local (min d 16) (le_min hd (by decide)) (min_le_right _ _)
    have h : ((min d 16 : ℚ):ℝ) ≤ d := by exact_mod_cast min_le_left d (16:ℚ)
    refine (Real.exp_le_exp.mpr (neg_le_neg h)).trans ?_
    rw [hpow]
    unfold decayHi
    rw [Rat.cast_pow,Rat.cast_add]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [(abs_le.mp hm).2]) _

/-- SPEC: LightRT lightbsdf.h lb_stack_power. d is an enclosure of
4π times the optical turn. e is the observed binary32 result. -/
def decayAt (d : B) (e : ℚ) : B :=
  ⟨e, max (e - decayLo (d.v+d.e)) (decayHi (max 0 (d.v-d.e)) - e)⟩

theorem decayAt_ok {d : B} {D : ℝ} (hd : d.covers D) (hp : 0 ≤ D) (e : ℚ) :
    (decayAt d e).covers (Real.exp (-D)) := by
  have lo : ((max 0 (d.v-d.e) : ℚ):ℝ) ≤ D := by
    push_cast
    exact max_le hp (by linarith [(abs_le.mp hd).2])
  have hi : D ≤ ((d.v+d.e : ℚ):ℝ) := by push_cast; linarith [(abs_le.mp hd).1]
  have h0 : 0 ≤ d.v+d.e := by exact_mod_cast hp.trans hi
  have hl := (decay_range _ h0).1.trans (Real.exp_le_exp.mpr (neg_le_neg hi))
  have hu := (Real.exp_le_exp.mpr (neg_le_neg lo)).trans (decay_range _ (le_max_left _ _)).2
  simp only [B.covers, decayAt, Rat.cast_max, Rat.cast_sub, abs_le]
  constructor
  · linarith [le_max_right ((e:ℝ) - decayLo (d.v+d.e))
      ((decayHi (max 0 (d.v-d.e)):ℝ) - e)]
  · exact le_max_of_le_left (by linarith)

def depth32 (turn : B) := (B.mk (13176795/1048576) (1/1000000)).mul turn

theorem depth32_ok {turn : B} {T : ℝ} (ht : turn.covers T) :
    (depth32 turn).covers (4*Real.pi*T) := by
  have h : (B.mk (13176795/1048576) (1/1000000)).covers (4*Real.pi) := by
    norm_num [B.covers, abs_le]
    constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  exact h.mul ht

/- CPU expf observed at one eighth turn. A one-percent perturbation fails. -/
set_option maxHeartbeats 5000000 in
theorem decay_sample :
    let d := depth32 (point (1/8))
    let e := 13950562/67108864
    (decayAt d e).e < 1/1000000 ∧
    (decayAt d (e-1/67108864)).e < 1/1000000 ∧
    (decayAt d (e+1/67108864)).e < 1/1000000 ∧ 1/1000 < (decayAt d (e*101/100)).e := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
