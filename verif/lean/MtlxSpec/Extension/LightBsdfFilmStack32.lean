import MtlxSpec.Extension.LightBsdfFilmStack
import MtlxSpec.Extension.LightBsdfFilmBinary32

/-! EXT-SUPPORT: EXT-004 — binary32 certificates for the stack termination.
The scaled matrix and terminal admittances enter as enclosures. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open Stack
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

def B.neg (x : B) : B := ⟨-x.v,x.e⟩

theorem B.covers.neg {a : B} {x : ℝ} (h : a.covers x) : a.neg.covers (-x) := by
  simp only [B.covers, B.neg, Rat.cast_neg, neg_sub_neg, abs_sub_comm x]
  exact h

/-- SPEC: LightRT lightbsdf.h lb_stack_power. The stack guard tests zero. -/
def stackRatio (n d : B) : B :=
  if 0 < d.v then clip (n.ratio d) else ⟨1, if d.v+d.e ≤ 0 then 0 else 1⟩

theorem stackRatio_covers {n d : B} {x y z : ℝ} (hn : n.covers x) (hd : d.covers y)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (he : x = z*y) (hf : y ≤ 0 → z = 1) :
    (stackRatio n d).covers z := by
  unfold stackRatio
  split
  next h =>
    exact clip_covers (ratio_covers hn hd h.ne' ((abs_of_nonneg hz.1).trans_le hz.2) he) hz
  simp only [B.covers, Rat.cast_one]
  split
  next h =>
    have hh : (d.v:ℝ)+d.e ≤ 0 := by exact_mod_cast h
    rw [hf (by linarith [abs_le.mp hd])]
    simp
  rw [Rat.cast_one, abs_le]
  constructor <;> linarith [hz.1,hz.2]

def sumSquares (x y : B) := (x.mul x).add (y.mul y)

/-- SPEC: LightRT lightbsdf.h lb_stack_power. One polarization, separate
rounding of multiplies and adds, followed by the zero guard and clipping. -/
def stack32 (a b c d u v w : B) : B :=
  let x := u.mul (a.add (b.mul w))
  let y := (u.neg.mul b).mul v
  let z := d.mul v
  let t := (d.mul w).sub c
  stackRatio (sumSquares (x.sub z) (y.sub t)) (sumSquares (x.add z) (y.add t))

theorem stack32_covers {a b c d u v w : B} {m : Matrix} {U V W : ℝ}
    (ha : a.covers m.a) (hb : b.covers m.b) (hc : c.covers m.c) (hd : d.covers m.d)
    (hu : u.covers U) (hv : v.covers V) (hw : w.covers W)
    (hm : 0 ≤ det m) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (stack32 a b c d u v w).covers (reflectance m U V W) := by
  have hx := hu.mul (ha.add (hb.mul hw))
  have hy := (hu.neg.mul hb).mul hv
  have hz := hd.mul hv
  have ht := (hd.mul hw).sub hc
  apply stackRatio_covers (x := terminal m U V W (-1)) (y := terminal m U V W 1)
  · simp only [terminal, neg_one_mul, ← sub_eq_add_neg, sq]
    exact ((hx.sub hz).mul (hx.sub hz)).add ((hy.sub ht).mul (hy.sub ht))
  · simp only [terminal, one_mul, sq]
    exact ((hx.add hz).mul (hx.add hz)).add ((hy.add ht).mul (hy.add ht))
  · exact terminal_passive m U V W hm hU hV
  · unfold reflectance
    dsimp only
    split
    next h => exact (div_mul_cancel₀ _ h.ne').symm
    have hn : 0 ≤ terminal m U V W (-1) := by unfold terminal; positivity
    have hg : 0 ≤ 4*U*V*det m := by positivity
    linarith [terminal_gap m U V W]
  · intro h
    simp [reflectance, not_lt.mpr h]

/- Normal incidence on a quarter-wave film of index 2 over 1+i.
The normalized s and p matrices interchange the two off-diagonal entries. -/
set_option maxHeartbeats 2000000 in
theorem absorbing_quarter_wave :
    let s := stack32 (point 0) (point (1/4)) (point 1) (point 0)
      (point 1) (point 1) (point 1)
    let p := stack32 (point 0) (point 1) (point (1/4)) (point 0)
      (point 1) (point (1/2)) (point (-1/2))
    s.v = 12905551/33554432 ∧ p.v = s.v ∧
      |s.v - 5/13| ≤ s.e ∧ s.e ≤ 1/1000000 ∧
      |p.v - 5/13| ≤ p.e ∧ p.e ≤ 1/1000000 := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
