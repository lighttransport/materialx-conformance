import MtlxSpec.Extension.LightBsdfFilmOutput

/-! EXT-SUPPORT: EXT-004 — three-lane sampling at the wrap boundary. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- SPEC: LightRT spt_kernel.h spt_third_nm. Both complements round upward. -/
def thirdCut (j : ℕ) : ℚ := if j = 1 then 11184811/16777216 else 11184811/33554432

def thirdNm (k j : ℕ) (f : Bool) :=
  if packetPhase k j 3 = 1 ∧ (k:ℚ)/16777216 < thirdCut j then 780 else sampleNm k j 3 f

private theorem phase_bounds {x : ℚ} (hx : 0 ≤ x) (hu : x ≤ 7/4) (hl : 1 ≤ x) :
    1 ≤ round32 x ∧ round32 x < 2 := by
  have pos : 0 < x := by linarith
  have hm : round32 x = magnitudeRat (nearestMagnitude x) := by
    apply roundRat_value_positive x pos
    rw [← abs_of_pos pos]
    apply lt_maxMag
    rw [abs_of_pos pos]; linarith
  have hn := nearestMagnitude_nearest x hx 0x3f800000 (by decide)
  rw [show magnitudeRat 0x3f800000 = 1 by decide +kernel,
    abs_of_nonpos (by linarith : 1-x ≤ 0)] at hn
  have hr : |round32 x-x| ≤ 1/100 := by
    have he : |x| ≤ 2 := by rw [abs_of_pos pos]; linarith
    exact (round32_error x (lt_maxMag (by linarith))).trans
      ((add_le_add (mul_le_mul_of_nonneg_left he u32q_nonneg) (le_refl _)).trans (by decide +kernel))
  constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hr).2]

private theorem offsets (j : ℕ) (hj : j < 3) :
    (j:ℚ)/3 ≤ round32 ((j:ℚ)/3) ∧ round32 ((j:ℚ)/3) ≤ 3/4 ∧
    round32 ((j:ℚ)/3) ≤ (j:ℚ)/3 + 1/50331648 := by
  interval_cases j <;> decide +kernel

private theorem cut_before (k j : ℕ) (hj : j < 3) (hn : j ≠ 0) :
    (k:ℚ)/16777216 < thirdCut j ↔ (k:ℚ)/16777216 + (j:ℚ)/3 < 1 := by
  interval_cases j
  · contradiction
  · have hd : (k:ℚ) ≤ 11184810 ∨ 11184811 ≤ (k:ℚ) := by
      exact_mod_cast (show k ≤ 11184810 ∨ 11184811 ≤ k by omega)
    norm_num [thirdCut]
    rcases hd with h'|h' <;> constructor <;> intro <;> linarith
  · have hd : (k:ℚ) ≤ 5592405 ∨ 5592406 ≤ (k:ℚ) := by
      exact_mod_cast (show k ≤ 5592405 ∨ 5592406 ≤ k by omega)
    norm_num [thirdCut]
    rcases hd with h'|h' <;> constructor <;> intro <;> linarith

theorem third_error (k j : ℕ) (hk : k < 16777216) (hj : j < 3) (f : Bool) :
    |thirdNm k j f - idealNm k j 3| ≤ 1/5000 := by
  let x := (k:ℚ)/16777216 + (j:ℚ)/3
  let z := (k:ℚ)/16777216 + round32 ((j:ℚ)/3)
  have hy : packetPhase k j 3 = round32 z := by
    unfold packetPhase
    rw [Radix.draw_exact k hk.le]
    rfl
  have hu : (k:ℚ) < 16777216 := by exact_mod_cast hk
  have hn : 0 ≤ x := by unfold x; positivity
  have hx : x ≤ z ∧ z ≤ 7/4 ∧ z ≤ x+1/50331648 := by
    obtain ⟨a,b,c⟩ := offsets j hj
    unfold x z
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨h1,h2,h3⟩ := hx
  have he := sample_error k j 3 hk hj f
  dsimp only at he
  push_cast at he
  have cut : packetPhase k j 3 = 1 → ((k:ℚ)/16777216 < thirdCut j ↔ x < 1) := by
    intro h
    by_cases hj0 : j = 0
    · subst j
      unfold packetPhase at h
      rw [Radix.draw_exact k hk.le,show round32 (((0:ℕ):ℚ)/(3:ℕ)) = 0 by decide +kernel] at h
      rw [add_zero,Radix.draw_exact k hk.le] at h
      linarith
    exact cut_before k j hj hj0
  unfold thirdNm
  by_cases h : x < 1
  · have hg : 3*k+j*16777216 < 50331648 := by
      unfold x at h
      exact_mod_cast (show 3*(k:ℚ)+j*16777216 < 50331648 by linarith)
    have hg' : 3*(k:ℚ)+j*16777216 ≤ 50331647 := by
      exact_mod_cast (show 3*k+j*16777216 ≤ 50331647 by omega)
    have hz : z ≤ 1 := by unfold x at h3; linarith
    have hr : 0 ≤ packetPhase k j 3 ∧ packetPhase k j 3 ≤ 1 := by
      rw [hy]; exact roundRat_unit_interval z (hn.trans h1) hz
    have ix : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨hn,h⟩)
    rw [ix] at he
    rcases hr.2.eq_or_lt with eq|lt
    · rw [ite_eq_left ⟨eq,(cut eq).mpr h⟩]
      have hv : sampleNm k j 3 f = 380 := by
        unfold sampleNm sampleArg
        rw [eq]
        cases f <;> decide +kernel
      rw [hv,eq] at he
      norm_num at he
      convert he using 2
      ring
    · have iy : ⌊packetPhase k j 3⌋ = 0 :=
        Int.floor_eq_iff.mpr (by norm_num; exact ⟨hr.1,lt⟩)
      rw [ite_eq_right (fun a => lt.ne a.1)]
      simpa [iy] using he
  · have hr := phase_bounds (hn.trans h1) h2 ((le_of_not_gt h).trans h1)
    have ix : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
    have iy : ⌊packetPhase k j 3⌋ = 1 := by
      rw [hy]
      exact Int.floor_eq_iff.mpr (by norm_num; exact hr)
    rw [ite_eq_right (fun a => h ((cut a.1).mp a.2))]
    rw [ix,iy] at he
    simpa using he

/-- SPEC: LightRT spt_shade.comp. Arithmetic of the SPIR-V helper
checked by check-lightbsdf-contraction.py. The hex constants are
binary32 magnitudes from OpConstant. The final multiply-add may fuse. -/
def shaderThird (hero : ℚ) (j : ℕ) (fused : Bool) :=
  let a := magnitudeRat 0x3eaaaaab
  let b := magnitudeRat 0x3f2aaaab
  let off := if j = 1 then a else if j = 2 then b else 0
  let x := round32 (hero+off)
  if x = 1 ∧ hero < (if j = 1 then b else a) then (780:ℚ)
  else
    let u := round32 (x-(⌊x⌋:ℚ))
    round32 (380 + if fused then 400*u else round32 (400*u))

theorem shaderThird_eq (k j : ℕ) (hk : k < 16777216) (hj : j < 3) (f : Bool) :
    shaderThird (k/16777216) j f = thirdNm k j f := by
  have off : (if j = 1 then magnitudeRat 0x3eaaaaab else
      if j = 2 then magnitudeRat 0x3f2aaaab else 0) = round32 ((j:ℚ)/(3:ℕ)) := by
    interval_cases j <;> decide +kernel
  have cut : (if j = 1 then magnitudeRat 0x3f2aaaab else magnitudeRat 0x3eaaaaab) =
      thirdCut j := by interval_cases j <;> decide +kernel
  simp only [shaderThird,off,cut,thirdNm,sampleNm,sampleArg,packetPhase,
    Radix.draw_exact k hk.le,Int.fract]

theorem shaderThird_error (k j : ℕ) (hk : k < 16777216) (hj : j < 3) (f : Bool) :
    |shaderThird (k/16777216) j f - idealNm k j 3| ≤ 1/5000 := by
  rw [shaderThird_eq k j hk hj]
  exact third_error k j hk hj f

theorem third_edges :
    thirdNm 11184810 1 false = 780 ∧ thirdNm 5592405 2 false = 780 ∧
    thirdNm 11184811 1 false = 380 ∧ thirdNm 5592406 2 false = 380 := by
  decide +kernel

/-- SPEC: LightRT spt_kernel.h spt_third_nm. Value and predicate
registers of the sm_86 probe. The predicated tail leaves R5 at the
endpoint when P0 is set. Inputs are finite and lane indices are 0..2. -/
def sassThird (hero : ℚ) (lane : ℕ) (fused : Bool) : ℚ :=
  let r2 := magnitudeRat 0x3f2aaaab
  let r5 := magnitudeRat 0x44430000
  let p0 := lane ≠ 2
  let p1 := lane ≠ 1
  let r0 := if p0 then 0 else magnitudeRat 0x3f2aaaab
  let r2 := if ¬p1 then r2 else magnitudeRat 0x3eaaaaab
  let r0 := if p1 then r0 else magnitudeRat 0x3eaaaaab
  let r0 := round32 (r0+hero)
  let p0 := r0 ≠ 1
  let p0 := r2 > hero ∧ ¬p0
  if ¬p0 then
    let r3 := (⌊r0⌋:ℚ)
    if fused then
      let r7 := magnitudeRat 0x43c80000
      let r4 := round32 (r0 + -r3)
      round32 (r4*r7+380)
    else
      let r3 := round32 (r0 + -r3)
      let r4 := round32 (r3*400)
      round32 (r4+380)
  else r5

theorem sassThird_eq (hero : ℚ) (j : ℕ) (hj : j < 3) (f : Bool) :
    sassThird hero j f = shaderThird hero j f := by
  have h780 : magnitudeRat 0x44430000 = 780 := by decide +kernel
  have h400 : magnitudeRat 0x43c80000 = 400 := by decide +kernel
  simp only [sassThird,ite_not]
  interval_cases j <;> cases f <;>
    simp [shaderThird,h780,h400,sub_eq_add_neg,add_comm,mul_comm,and_comm]

theorem sassThird_error (k j : ℕ) (hk : k < 16777216) (hj : j < 3) (f : Bool) :
    |sassThird (k/16777216) j f - idealNm k j 3| ≤ 1/5000 := by
  rw [sassThird_eq _ j hj]
  exact shaderThird_error k j hk hj f

/-- SPEC: LightRT spt_kernel.h spt_start_path, sm_86 k_raygen.
R9 is reused for the inactive fourth lane. P2 and P3 guard the
floor, subtraction, multiplication and addition for lanes one and two. -/
def raygenNm (h : ℚ) (lane : ℕ) : ℚ :=
  let a := magnitudeRat 0x3eaaaaab
  let b := magnitudeRat 0x3f2aaaab
  let r3 := round32 (0+h)
  let r4 := round32 (h+a)
  let r8 := round32 (h+b)
  let p0 := h ≥ a
  let p3 := r8 = 1 ∧ ¬p0
  let p2 := h < b ∧ ¬(r4 ≠ 1)
  let scale := fun x : ℚ => round32 (round32 (round32 (x - ⌊x⌋) * 400) + 380)
  if lane = 1 then if ¬p2 then scale r4 else 780
  else if lane = 2 then if ¬p3 then scale r8 else 780
  else if ¬(r3 = 1 ∧ ¬p0) then scale r3 else 780

theorem raygenNm_eq (h : ℚ) (j : ℕ) (hj : j < 4) :
    raygenNm h j = shaderThird h (j % 3) false := by
  simp only [raygenNm, ite_not]
  interval_cases j <;> simp [shaderThird, not_le, and_comm, mul_comm, add_comm]

theorem raygenNm_error (k j : ℕ) (hk : k < 16777216) (hj : j < 4) :
    |raygenNm (k/16777216) j - idealNm k (j % 3) 3| ≤ 1/5000 := by
  rw [raygenNm_eq _ _ hj]
  exact shaderThird_error _ _ hk (Nat.mod_lt _ (by decide)) _

end MtlxSpec.Extension.LightBsdfFilm.F32
