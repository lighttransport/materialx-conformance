import MtlxSpec.Extension.LightBsdfFilmPath

/-! EXT-SUPPORT: EXT-004 — roulette for continuous spectral camera paths. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- SPEC: LightRT spt_kernel.h spt_roulette. The continuous LightBSDF
branch uses the binary32 literal 0.95f. Include its representation error. -/
def rouletteCap : B :=
  let v := round32 (19/20)
  ⟨v,19/20-v⟩

theorem cap_exact : rouletteCap.v = 15938355/2^24 ∧ rouletteCap.v < 19/20 := by
  decide +kernel

def packetQ (a b c d : B) : B :=
  let m := ((((point 0).upper a).upper b).upper c).upper d
  if m.v+m.e ≤ rouletteCap.v then m
  else if 19/20 ≤ m.v-m.e then rouletteCap
  else m.lower rouletteCap

noncomputable def packetReal (a b c d : ℝ) :=
  min (max (max (max (max 0 a) b) c) d) (19/20)

theorem packetQ_ok {a b c d : B} {A H C D : ℝ}
    (ha : a.covers A) (hb : b.covers H) (hc : c.covers C) (hd : d.covers D) :
    (packetQ a b c d).covers (packetReal A H C D) := by
  have h0 : (point 0).covers 0 := by norm_num [point,B.covers]
  have hv : (rouletteCap.v:ℝ) < 19/20 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr cap_exact.2
    push_cast at h
    exact h
  have hcap : rouletteCap.covers (19/20) := by
    change |(rouletteCap.v:ℝ)-19/20| ≤ ((19/20-rouletteCap.v : ℚ):ℝ)
    push_cast
    rw [abs_of_neg (sub_neg.mpr hv)]
    linarith
  have hm := (((h0.upper ha).upper hb).upper hc).upper hd
  unfold packetQ packetReal
  dsimp only
  split
  next h =>
    have hl := (Rat.cast_le (K := ℝ)).mpr h
    rw [Rat.cast_add] at hl
    rw [min_eq_left (by linarith [(abs_le.mp hm).1])]
    exact hm
  split
  next h =>
    have hl := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hl
    rw [min_eq_right (by linarith [(abs_le.mp hm).2])]
    exact hcap
  exact hm.lower hcap

/-- SPEC: LightRT spt_kernel.h spt_roulette. Historical divisor q before grid correction. A killed lane contributes
zero downstream. Equality with the draw kills the path. -/
def rouletteValue (t q : B) (u : ℚ) : ℚ :=
  if u < q.v then (t.divide q).v else 0

/-- When the comparison is unresolved, enclose both continuations
about the actual result. Near zero use the shared maximum instead
of dividing by an interval that contains zero. -/
def rouletteBound (t q : B) (u : ℚ) : B :=
  let v := rouletteValue t q u
  if q.v+q.e ≤ u then ⟨v,|v|⟩
  else if q.e < q.v then
    let r := t.divide q
    if u < q.v-q.e then observed r v
    else ⟨v,max |v| (observed r v).e⟩
  else ⟨v,max |v| |v-max 1 ((t.v+t.e)/(19/20))|⟩

theorem rouletteBound_ok {t q : B} {T Q : ℝ} {u : ℚ}
    (ht : t.covers T) (hq : q.covers Q) (hu : 0 ≤ u) (hT : 0 ≤ T)
    (hmax : min T (19/20) ≤ Q) :
    (rouletteBound t q u).covers (if (u:ℝ) < Q then T/Q else 0) := by
  have hl : (q.v:ℝ)-q.e ≤ Q := by linarith [(abs_le.mp hq).2]
  have hh : Q ≤ (q.v:ℝ)+q.e := by linarith [(abs_le.mp hq).1]
  let v := rouletteValue t q u
  unfold rouletteBound
  dsimp only
  split
  next h =>
    have he : (q.v:ℝ)+q.e ≤ u := by exact_mod_cast h
    simp [B.covers,not_lt.mpr (hh.trans he)]
  split
  next hp =>
    have hr := observed_ok (ht.divide hq hp) v
    split
    next h =>
      have he : (u:ℝ) < q.v-q.e := by exact_mod_cast h
      rw [ite_eq_left (he.trans_le hl)]
      exact hr
    simp only [B.covers,Rat.cast_max,Rat.cast_abs]
    split
    · exact le_max_of_le_right hr
    · rw [sub_zero]; exact le_max_left _ _
  have hb : (if (u:ℝ) < Q then T/Q else 0) ∈
      Set.Icc (0:ℝ) (max 1 (((t.v:ℝ)+t.e)/(19/20))) := by
    split
    next h =>
      have hp : 0 < Q := lt_of_le_of_lt (by exact_mod_cast hu) h
      refine ⟨div_nonneg hT hp.le,?_⟩
      rcases min_le_iff.mp hmax with h1|h2
      · exact le_max_of_le_left ((div_le_one hp).mpr h1)
      · exact le_max_of_le_right (div_le_div₀ (by linarith [(abs_le.mp ht).1]) (by linarith [(abs_le.mp ht).1]) (by norm_num) h2)
    exact ⟨le_rfl,le_max_of_le_left zero_le_one⟩
  simp only [B.covers]
  push_cast
  rw [abs_le]
  constructor
  · linarith [hb.2, (abs_le.mp (le_max_right |(v:ℝ)|
      |(v:ℝ)-max 1 (((t.v:ℝ)+t.e)/(19/20))|)).1]
  · exact le_trans (sub_le_self _ hb.1) ((le_abs_self _).trans (le_max_left _ _))

theorem roulette_lane {a b c d : B} {A H C D : ℝ} {u : ℚ}
    (ha : a.covers A) (hb : b.covers H) (hc : c.covers C) (hd : d.covers D)
    (hA : 0 ≤ A) (hu : 0 ≤ u) :
    let Q := packetReal A H C D
    (rouletteBound a (packetQ a b c d) u).covers (if (u:ℝ) < Q then A/Q else 0) := by
  apply rouletteBound_ok ha (packetQ_ok ha hb hc hd) hu hA
  exact min_le_min (((le_max_right 0 A).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))) le_rfl

/-- The capped draw 15938355/2²⁴ is reachable on the grid used by
spt_rnd. The device kills at equality but 19/20 is strictly larger. -/
theorem cap_crossing :
    let u : ℚ := 15938355/2^24
    let t := point 1
    let q := packetQ t t t t
    let r := rouletteBound t q u
    q.v = u ∧ u < 19/20 ∧ r.v = 0 ∧ 20/19 ≤ r.e ∧ r.e < 1053/1000 := by
  decide +kernel

theorem roulette_replay :
    let z := point 0
    let a := point (3/8)
    let q := packetQ a z z (point (3/4))
    let keep := rouletteBound a q (1/2)
    let kill := rouletteBound a q (7/8)
    let tiny : B := ⟨0,1/2^90⟩
    q.v = 3/4 ∧ keep.v = 1/2 ∧ keep.e < 1/1000000 ∧
    kill.v = 0 ∧ kill.e = 0 ∧
    (rouletteBound tiny (packetQ tiny z z z) 0).e = 1 := by
  decide +kernel

/-- The accepted lane is sent to the same environment and pixel
accumulator. A killed lane has zero future radiance. -/
theorem roulette_pixel {a b c d mis env medium xyz band cmf : B}
    {A H C D M L K X S F : ℝ} {u : ℚ}
    (ha : a.covers A) (hb : b.covers H) (hc : c.covers C) (hd : d.covers D)
    (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hm : mis.covers M) (hl : env.covers L) (hk : medium.covers K)
    (hx : xyz.covers X) (hs : band.covers S) (hf : cmf.covers F) (mode : DeviceMode) :
    let t := rouletteBound a (packetQ a b c d) u
    let out := deposit mode xyz band (miss32 mis t env medium) cmf
    let Q := packetReal A H C D
    let r := max 0 (M*(if (u:ℝ) < Q then A/Q else 0)*L*K)
    out.1.covers (r*F*100+X) ∧ out.2.covers (S+r*100/5) := by
  have ht := roulette_lane ha hb hc hd hA hu
  exact deposit_ok hx hs (((hm.mul ht).mul hl).mul hk) hf mode

/-- SPEC: LightRT spt_kernel.h spt_rnd. Count draws k/2²⁴ strictly
below the given survival threshold. No distribution assumption. -/
def keptDraws (q : ℚ) := ⌈q*16777216⌉₊

theorem kept_iff (q : ℚ) (k : ℕ) :
    k < keptDraws q ↔ (k:ℚ)/16777216 < q := by
  rw [keptDraws,Nat.lt_ceil,div_lt_iff₀ (by norm_num)]

theorem kept_count (q : ℚ) (hq : q ≤ 1) :
    ((Finset.range 16777216).filter (fun k : ℕ => (k:ℚ)/16777216 < q)).card = keptDraws q := by
  have hu : keptDraws q ≤ 16777216 := by
    rw [keptDraws,Nat.ceil_le]
    push_cast
    linarith
  have h : (Finset.range 16777216).filter (fun k : ℕ => (k:ℚ)/16777216 < q) =
      Finset.range (keptDraws q) := by
    ext k
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,← kept_iff]
    exact and_iff_right_of_imp (fun hk => hk.trans_le hu)
  rw [h,Finset.card_range]

theorem kept_cap :
    keptDraws rouletteCap.v = 15938355 ∧ keptDraws (19/20) = 15938356 := by
  decide +kernel

/-- Under a uniform draw on the finite grid, exact division on survival
can overweight the lane. The excess is less than one grid cell times
the surviving throughput. Rounding of division is accounted separately. -/
theorem grid_excess (q t : ℚ) (hq : 0 < q) (ht : 0 < t) :
    let mean := (keptDraws q:ℚ)/16777216*(t/q)
    0 ≤ mean-t ∧ mean-t < t/q/16777216 := by
  have hlo : q*16777216 ≤ (keptDraws q:ℚ) := Nat.le_ceil _
  have hhi : (keptDraws q:ℚ) < q*16777216+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have he : q*(t/q) = t := by field_simp
  have hpos : 0 < t/q := by positivity
  dsimp only
  constructor
  · linarith [mul_le_mul_of_nonneg_right hlo hpos.le]
  · linarith [mul_lt_mul_of_pos_right hhi hpos]

theorem small_grid_bias :
    let q : ℚ := 3/2^25
    keptDraws q = 2 ∧ (keptDraws q:ℚ)/16777216*(q/q) = (4/3)*q := by
  decide +kernel

/-- Production correction for the finite uniform grid. Keep exactly
the original decisions and divide by their actual probability. -/
def gridQ (q : ℚ) := (keptDraws q : ℚ)/16777216

theorem gridQ_exact {q : ℚ} (hu : q ≤ 1) : round32 (gridQ q) = gridQ q := by
  apply Radix.draw_exact
  rw [keptDraws,Nat.ceil_le]
  push_cast
  linarith

theorem gridQ_same (q : ℚ) (k : ℕ) :
    (k:ℚ)/16777216 < gridQ q ↔ (k:ℚ)/16777216 < q := by
  rw [gridQ,div_lt_div_iff_of_pos_right (by norm_num),Nat.cast_lt,kept_iff]

theorem gridQ_bounds {q : ℚ} (hq : 0 < q) (hu : q ≤ 1) :
    0 < gridQ q ∧ gridQ q ≤ 1 := by
  have hl : q*16777216 ≤ (keptDraws q:ℚ) := Nat.le_ceil _
  have hh : keptDraws q ≤ 16777216 := by
    rw [keptDraws,Nat.ceil_le]
    push_cast
    linarith
  have hh' : (keptDraws q:ℚ) ≤ 16777216 := by exact_mod_cast hh
  unfold gridQ
  constructor <;> linarith

theorem corrected_mean {q : ℚ} (hq : 0 < q) (hu : q ≤ 1) (t : ℚ) :
    (keptDraws q:ℚ)/16777216*(t/gridQ q) = t := by
  change gridQ q * (t/gridQ q) = t
  have h := (gridQ_bounds hq hu).1
  field_simp

/-- With rounded division, only its error remains in the mean.
The hypothesis covers representable ratios of practical magnitude. -/
theorem corrected_mean32 {q t : ℚ} (hq : 0 < q) (hu : q ≤ 1)
    (ht : |t/gridQ q| ≤ 1000) :
    |gridQ q*round32 (t/gridQ q)-t| ≤ u32q*|t|+gridQ q*eta32q := by
  have hp := (gridQ_bounds hq hu).1
  have he : gridQ q*(t/gridQ q) = t := corrected_mean hq hu t
  have h := mul_le_mul_of_nonneg_left
    (round32_error (t/gridQ q) (lt_maxMag ht)) hp.le
  have hv : gridQ q * |t/gridQ q| = |t| := by
    simpa only [abs_mul, abs_of_pos hp] using congrArg abs he
  rw [show gridQ q*round32 (t/gridQ q)-t =
      gridQ q*(round32 (t/gridQ q)-t/gridQ q) by rw [mul_sub,he],
      abs_mul,abs_of_pos hp]
  apply h.trans
  rw [mul_add,← mul_assoc,mul_comm (gridQ q) u32q,mul_assoc,hv]

/-- Uniform mean on all 2²⁴ draws. The hash distribution itself
is outside this calculation. -/
def uniformGridMean (q weight : ℚ) :=
  (∑ k ∈ Finset.range 16777216, if (k:ℚ)/16777216 < q then weight else 0)/16777216

theorem grid_mean (q weight : ℚ) (hu : q ≤ 1) :
    uniformGridMean q weight = gridQ q * weight := by
  unfold uniformGridMean gridQ
  rw [← Finset.sum_filter,Finset.sum_const,kept_count q hu,nsmul_eq_mul]
  ring

theorem corrected_grid32 {q t : ℚ} (hq : 0 < q) (hu : q ≤ 1)
    (ht : |t/gridQ q| ≤ 1000) :
    |uniformGridMean q (round32 (t/round32 (gridQ q))) - t| ≤
      u32q*|t|+gridQ q*eta32q := by
  rw [gridQ_exact hu,grid_mean _ _ hu]
  exact corrected_mean32 hq hu ht

/-- The exact grid mean for an actual binary32 division on a small
lane. Even perfect division cannot remove the probability mismatch. -/
theorem small_grid_replay :
    let q : ℚ := 3/2^25
    uniformGridMean q (round32 (q/q)) = (4/3)*q ∧
    uniformGridMean q (round32 (q/gridQ q)) = q := by
  intro q
  have hu : q ≤ 1 := by norm_num [q]
  rw [grid_mean _ _ hu,grid_mean _ _ hu]
  clear hu
  decide +kernel +revert

end MtlxSpec.Extension.LightBsdfFilm.F32
