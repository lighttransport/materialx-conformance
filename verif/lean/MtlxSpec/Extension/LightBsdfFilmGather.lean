import MtlxSpec.Extension.LightBsdfFilmWrap

/-! EXT-SUPPORT: EXT-004 — gathering uses a stratified host draw. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- SPEC: LightRT spt_light.h spt_light_iteration, 16 ≤ n ≤ 64, i < n. -/
def gatherHero (i n k : ℕ) : ℚ :=
  round32 (round32 (round32 i + round32 (k / 16777216 : ℚ)) / round32 n)

/-- SPEC: LightRT spt_light.h spt_k_view_flush, exact stratified reference. -/
def gatherIdeal (i n k j : ℕ) : ℚ :=
  380 + 400 * Int.fract (((i:ℚ) + k / 16777216) / n + j / 3)

-- Synthetic full-grid draw. No assertion of reachability from SPT_VIEW_PASS.
theorem gather_upper_wrap :
    gatherHero 15 16 16777215 = 1 ∧
    shaderThird (gatherHero 15 16 16777215) 0 false = 380 ∧
    gatherIdeal 15 16 16777215 0 > 779 := by decide +kernel

private theorem margin {x lim err : ℚ} (h : |x| ≤ lim) (hl : lim ≤ 1000)
    (he : u32q*lim + eta32q ≤ err) : |round32 x-x| ≤ err :=
  (round32_error x (lt_maxMag (h.trans hl))).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h u32q_nonneg) (le_refl _)).trans he)

private theorem host_error (x n : ℚ) (hx : 0 ≤ x) (hu : x ≤ n)
    (hl : 16 ≤ n) (hh : n ≤ 64) :
    |round32 (round32 x / n) - x/n| ≤ 2/16500000 := by
  have hn : 0 < n := by linarith
  have ha : |round32 x-x| ≤ n/16500000 := by
    apply margin (lim := n) (by rwa [abs_of_nonneg hx]) (by linarith)
    have h : u32q + eta32q ≤ 1/16500000 := by decide +kernel
    have e : 0 ≤ eta32q := by decide +kernel
    linarith [mul_le_mul_of_nonneg_right h hn.le,
      mul_le_mul_of_nonneg_left hl e]
  have hb : |round32 x/n - x/n| ≤ 1/16500000 := by
    rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    linarith
  have hc : |round32 (round32 x/n) - round32 x/n| ≤ 1/16500000 := by
    apply margin (lim := 101/100) _ (by norm_num) (by decide +kernel)
    rw [abs_of_nonneg (div_nonneg (round32_nonneg hx (by linarith)) hn.le)]
    linarith [(abs_le.mp hb).2, (div_le_one hn).mpr hu]
  linarith [abs_sub_le (round32 (round32 x/n)) (round32 x/n) (x/n)]

private theorem scale_error (z : ℚ) (hz : 0 ≤ z) (hu : z ≤ 1) (f : Bool) :
    |round32 (380 + if f then 400*round32 z else round32 (400*round32 z)) -
      (380+400*z)| ≤ 1/10000 := by
  have hc : |round32 z-z| ≤ 1/16000000 :=
    margin (lim := 1) (by rwa [abs_of_nonneg hz]) (by norm_num) (by decide +kernel)
  have h : 0 ≤ round32 z ∧ round32 z ≤ 1 := roundRat_unit_interval z hz hu
  let a := if f then 400*round32 z else round32 (400*round32 z)
  have hd : |a-400*round32 z| ≤ 1/40000 := by
    unfold a
    split
    · norm_num
    apply margin (lim := 400) _ (by norm_num) (by decide +kernel)
    rw [abs_of_nonneg (by linarith [h.1])]
    linarith [h.2]
  obtain ⟨d1,d2⟩ := abs_le.mp hd
  have he : |round32 (380+a)-(380+a)| ≤ 1/20000 :=
    margin (lim := 781) (abs_le.mpr (by constructor <;> linarith [h.1,h.2]))
      (by norm_num) (by decide +kernel)
  change |round32 (380+a)-(380+400*z)| ≤ _
  obtain ⟨c1,c2⟩ := abs_le.mp hc
  obtain ⟨e1,e2⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith only [c1,c2,d1,d2,e1,e2]

private theorem phase_error (v h : ℚ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (he : |h-v| ≤ 2/16500000) (j : ℕ) (hj : j < 3) :
    |round32 (h + round32 ((j:ℚ)/3)) - (v + (j:ℚ)/3)| ≤ 1/4000000 := by
  have ho : |round32 ((j:ℚ)/3) - (j:ℚ)/3| ≤ 1/50000000 := by
    interval_cases j <;> decide +kernel
  have j' : (j:ℚ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
  have j0 : 0 ≤ (j:ℚ) := by positivity
  obtain ⟨a,b⟩ := abs_le.mp he
  obtain ⟨c,d⟩ := abs_le.mp ho
  have hs : |round32 (h + round32 ((j:ℚ)/3)) - (h + round32 ((j:ℚ)/3))| ≤ 1/9400000 :=
    margin (lim := 7/4) (abs_le.mpr (by constructor <;> linarith))
      (by norm_num) (by decide +kernel)
  obtain ⟨e,g⟩ := abs_le.mp hs
  apply abs_le.mpr
  constructor <;> linarith only [a,b,c,d,e,g]

private theorem stable_phase (x y : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 5/3)
    (hy : 0 ≤ y) (he : |y-x| ≤ 1/4000000) (gap : 1/4000000 < |x-1|) :
    y ≠ 1 ∧ |Int.fract y - Int.fract x| ≤ 1/4000000 := by
  obtain ⟨a,b⟩ := abs_le.mp he
  have same : y ≠ 1 ∧ ⌊y⌋ = ⌊x⌋ := by
    rcases lt_abs.mp gap with hl|hr
    · have ix : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
      rw [ix]
      exact ⟨by linarith, Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)⟩
    · have ix : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
      rw [ix]
      exact ⟨by linarith, Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)⟩
  exact ⟨same.1, by simpa only [Int.fract, same.2, sub_sub_sub_cancel_right]⟩

/-- A sufficient separation from the wrap, checked by integer arithmetic
in the host replay. Both contraction modes use the same rounded hero. -/
theorem gather_error (i n k j : ℕ) (hi : i < n) (hn : 16 ≤ n) (hu : n ≤ 64)
    (hk : k < 16777216) (hj : j < 3) (f : Bool)
    (gap : 1/4000000 < |((i:ℚ) + k/16777216)/n + j/3 - 1|) :
    |shaderThird (gatherHero i n k) j f - gatherIdeal i n k j| ≤ 1/5000 := by
  let a := (i:ℚ) + k/16777216
  let v := a/n
  let h := gatherHero i n k
  let x := v+(j:ℚ)/3
  let z := h+round32 ((j:ℚ)/3)
  have nl : 16 ≤ (n:ℚ) := by exact_mod_cast hn
  have nh : (n:ℚ) ≤ 64 := by exact_mod_cast hu
  have np : (0:ℚ) < n := by linarith
  have an : 0 ≤ a := by unfold a; positivity
  have au : a ≤ n := by
    have hi' : (i:ℚ)+1 ≤ n := by exact_mod_cast hi
    have hk' : (k:ℚ) < 16777216 := by exact_mod_cast hk
    unfold a; linarith
  have vn : 0 ≤ v := div_nonneg an np.le
  have vu : v ≤ 1 := (div_le_one np).mpr au
  have hh : h = round32 (round32 a / n) := by
    unfold h gatherHero a
    rw [Radix.small_nat_exact i (by omega), Radix.small_nat_exact n (by omega),
        Radix.draw_exact k hk.le]
  have h0 : 0 ≤ h := by
    rw [hh]
    have r : round32 a ≤ 65 := by
      have t : |round32 a-a| ≤ 1 := margin (lim := 64)
        (by rw [abs_of_nonneg an]; linarith) (by norm_num) (by decide +kernel)
      linarith [(abs_le.mp t).2]
    exact round32_nonneg (div_nonneg (round32_nonneg an (by linarith)) np.le)
      ((div_le_iff₀ np).mpr (by linarith))
  have j' : (j:ℚ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
  have oz : 0 ≤ round32 ((j:ℚ)/3) ∧ round32 ((j:ℚ)/3) ≤ 1 :=
    roundRat_unit_interval _ (by positivity) (by linarith)
  have he := phase_error v h vn vu (by rw [hh]; exact host_error a n an au nl nh) j hj
  have hmax : h ≤ 2 := by
    rw [hh]
    unfold v at vu
    linarith [(abs_le.mp (host_error a n an au nl nh)).2]
  obtain ⟨ne,err⟩ := stable_phase x (round32 z) (by unfold x; positivity)
    (by unfold x; linarith) (round32_nonneg (add_nonneg h0 oz.1) (by linarith [oz.2])) he gap
  have off : (if j = 1 then magnitudeRat 0x3eaaaaab else
      if j = 2 then magnitudeRat 0x3f2aaaab else 0) = round32 ((j:ℚ)/3) := by
    interval_cases j <;> decide +kernel
  simp only [shaderThird,off]
  rw [ite_eq_right (fun q => ne q.1)]
  have scale := scale_error (Int.fract (round32 z)) (Int.fract_nonneg _) (Int.fract_lt_one _).le f
  apply le_trans (abs_sub_le _ (380+400*Int.fract (round32 z)) _)
  apply le_trans (add_le_add scale (le_refl _))
  change 1/10000 + |380+400*Int.fract (round32 z) - (380+400*Int.fract x)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℚ)<400)]
  linarith

/-- SPEC: LightRT spt_light.h spt_light_iteration. For each stratum count
and lane, the only stratum that can straddle the seam ends at or just
above (3-j)/3. Retain close cases using the exact integer distance. -/
def nearStrata (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 49).flatMap fun r =>
    let n := r+16
    (List.range 3).filterMap fun j =>
      let i := (n*(3-j)-1)/3
      let phase := 3*(i*16777216+k)+j*n*16777216
      let turn := 3*n*16777216
      if (phase-turn + (turn-phase))*4000000 ≤ turn then some (i,n,j) else none

def nearCheck (k : ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  let (i,n,j) := p
  let h := gatherHero i n k
  let w := gatherIdeal i n k j
  decide (|shaderThird h j false - w| ≤ 1/5000 ∧ |shaderThird h j true - w| ≤ 1/5000)

def nearDraws : List ℕ := [5592654,11184838,5592532,5592334,16777062]

set_option maxHeartbeats 40000000 in
private theorem checked_near (k : ℕ) (hk : k ∈ nearDraws) :
    (nearStrata k).all (nearCheck k) = true := by
  simp only [nearDraws, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem gather_near_error (i n k j : ℕ) (hn : 16 ≤ n) (hu : n ≤ 64)
    (hk : k ∈ nearDraws) (hj : j < 3) (f : Bool)
    (hi : i = (n*(3-j)-1)/3)
    (gap : let p := 3*(i*16777216+k)+j*n*16777216
           let t := 3*n*16777216
           (p-t + (t-p))*4000000 ≤ t) :
    |shaderThird (gatherHero i n k) j f - gatherIdeal i n k j| ≤ 1/5000 := by
  have mem : (i,n,j) ∈ nearStrata k := by
    rw [nearStrata, List.mem_flatMap]
    refine ⟨n-16, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hn]
    rw [List.mem_filterMap]
    refine ⟨j, List.mem_range.mpr hj, ?_⟩
    simp only [← hi]
    exact ite_eq_left gap
  have checked := checked_near k hk
  rw [List.all_eq_true] at checked
  have h := checked _ mem
  simp only [nearCheck, decide_eq_true_eq] at h
  cases f
  · exact h.1
  · exact h.2


private theorem integer_gap (i n k j : ℕ) (hn : 16 ≤ n)
    (gap : let p := 3*(i*16777216+k)+j*n*16777216
           let t := 3*n*16777216
           t < (p-t + (t-p))*4000000) :
    1/4000000 < |((i:ℚ) + k/16777216)/n + j/3 - 1| := by
  let p := 3*(i*16777216+k)+j*n*16777216
  let t := 3*n*16777216
  have nt : 0 < n := by omega
  have ht : 0 < (t:ℚ) := by unfold t; positivity
  have eq : ((i:ℚ) + k/16777216)/n + j/3 - 1 = ((p:ℚ)-t)/t := by
    unfold p t
    push_cast
    field_simp
  rw [eq,abs_div,abs_of_pos ht,lt_div_iff₀ ht]
  have hg : (t:ℚ) < ((↑(p-t):ℚ) + ↑(t-p))*4000000 := by exact_mod_cast gap
  rcases le_total p t with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, Nat.cast_zero] at hg
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    linarith only [hg]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, Nat.cast_zero] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    linarith only [hg]

/-- SPEC: LightRT spt_light.h. The host replay checks this integer-only
condition, independently of the floating-point wavelength computation. -/
def gatherCovered (i n k j : ℕ) : Prop :=
  let p := 3*(i*16777216+k)+j*n*16777216
  let t := 3*n*16777216
  (p-t + (t-p))*4000000 ≤ t → k ∈ nearDraws ∧ i = (n*(3-j)-1)/3

theorem gather_covered_error (i n k j : ℕ) (hi : i < n) (hn : 16 ≤ n) (hu : n ≤ 64)
    (hk : k < 16777216) (hj : j < 3) (f : Bool) (hc : gatherCovered i n k j) :
    |shaderThird (gatherHero i n k) j f - gatherIdeal i n k j| ≤ 1/5000 := by
  let p := 3*(i*16777216+k)+j*n*16777216
  let t := 3*n*16777216
  rcases lt_or_ge t ((p-t + (t-p))*4000000) with far|near
  · exact gather_error i n k j hi hn hu hk hj f (integer_gap i n k j hn far)
  obtain ⟨draw,index⟩ := hc near
  exact gather_near_error i n k j hn hu draw hj f index near

end MtlxSpec.Extension.LightBsdfFilm.F32
