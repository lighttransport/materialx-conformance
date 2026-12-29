import MtlxSpec.Extension.LightBsdfFilmPhase

/-! EXT-SUPPORT: EXT-004 — uniform phase certificate for prepared binary32 inputs. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf Binary32
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem rounding {x m e : ℚ} (hx : |x| ≤ m) (hm : m ≤ 300001)
    (he : u32q*m + eta32q ≤ e) : |round32 x-x| ≤ e := by
  have h : (300001:ℚ) < magnitudeRat maxFinite + pow2 103 := by
    rw [maxFinite_value]; norm_num [pow2]
  exact (round32_error x (lt_of_le_of_lt (hx.trans hm) h)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hx u32q_nonneg) le_rfl).trans he)

def opticalTurn (n d c l : ℚ) := round32 (round32 (round32 (n*d)*c)/l)

theorem opticalTurn_error {n d c l : ℚ} (hn : |n| ≤ 3) (hd : |d| ≤ 100000)
    (hc : |c| ≤ 1) (hl : 380 ≤ l) :
    |opticalTurn n d c l - n*d*c/l| ≤ 1/6000 := by
  have ha : |n*d| ≤ 300000 := by
    rw [abs_mul]
    exact (mul_le_mul hn hd (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 : |round32 (n*d)-n*d| ≤ 18/1000 :=
    rounding ha (by norm_num) (by norm_num [u32q,eta32q,pow2])
  have hb : |round32 (n*d)*c| ≤ 300001 := by
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) hc).trans
    linarith [abs_sub_abs_le_abs_sub (round32 (n*d)) (n*d)]
  have h2 : |round32 (round32 (n*d)*c)-round32 (n*d)*c| ≤ 18/1000 :=
    rounding hb le_rfl (by norm_num [u32q,eta32q,pow2])
  have h3 : |round32 (round32 (n*d)*c)-n*d*c| ≤ 36/1000 := by
    refine (abs_sub_le _ (round32 (n*d)*c) _).trans ?_
    rw [← sub_mul,abs_mul]
    linarith [(mul_le_of_le_one_right (abs_nonneg (round32 (n*d)-n*d)) hc)]
  have hp : 0 < l := by linarith
  have h4 : |round32 (round32 (n*d)*c)/l| ≤ 800 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith [abs_sub_abs_le_abs_sub (round32 (round32 (n*d)*c)) (round32 (n*d)*c)]
  have h5 : |opticalTurn n d c l-round32 (round32 (n*d)*c)/l| ≤ 1/20000 :=
    rounding h4 (by norm_num) (by norm_num [u32q,eta32q,pow2])
  refine (abs_sub_le _ (round32 (round32 (n*d)*c)/l) _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos hp]
  have h6 : |round32 (round32 (n*d)*c)-n*d*c| / l ≤ 1/10000 := by
    rw [div_le_iff₀ hp]; linarith
  linarith

theorem opticalPhase_error {n d c l : ℚ} (hn : |n| ≤ 3) (hd : |d| ≤ 100000)
    (hc : |c| ≤ 1) (hl : 380 ≤ l) (q : ℕ) (hq : |residual (opticalTurn n d c l) q| ≤ 1/2) :
    let p := halfPhase ⟨opticalTurn n d c l,1/6000⟩ q
    let t := 2*Real.pi*((n*d*c/l:ℚ):ℝ)
    |(p.1.v:ℝ)-Real.sin t| ≤ 1/700 ∧ |(p.2.v:ℝ)-Real.cos t| ≤ 1/700 := by
  have h : (B.mk (opticalTurn n d c l) (1/6000)).covers ((n*d*c/l:ℚ):ℝ) := by
    unfold B.covers; dsimp; exact_mod_cast opticalTurn_error hn hd hc hl
  obtain ⟨hs,ht⟩ := halfPhase_covers h q hq
  exact ⟨hs.trans (by norm_num [halfPhase]),ht.trans (by norm_num [halfPhase])⟩

end MtlxSpec.Extension.LightBsdfFilm.F32
