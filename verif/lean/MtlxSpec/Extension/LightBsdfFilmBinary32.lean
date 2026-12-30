import MtlxSpec.Extension.LightBsdfFilmOpaque
import MtlxSpec.Extension.LightBsdfBinary32Surface

/-! EXT-SUPPORT: EXT-004 — binary32 film error certificates, one rounding per
operation. Input intervals cover prepared interface and phase components.
All evaluations are rational. The real arguments appear only in specifications. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

structure B where
  v : ℚ
  e : ℚ

def B.covers (b : B) (x : ℝ) : Prop := |(b.v:ℝ)-x| ≤ (b.e:ℝ)
def point (v : ℚ) : B := ⟨v,0⟩
def rnd (q e : ℚ) : B :=
  ⟨round32 q, e + if |q| ≤ 1000 then u32q*|q|+eta32q else |round32 q-q|⟩

def B.add (a b : B) := rnd (a.v+b.v) (a.e+b.e)
def B.sub (a b : B) := rnd (a.v-b.v) (a.e+b.e)
def B.mul (a b : B) := rnd (a.v*b.v) (|a.v| *b.e + a.e*(|b.v|+b.e))
def B.upper (a b : B) : B := ⟨max a.v b.v, max a.e b.e⟩
def B.ratio (a b : B) := rnd (a.v/b.v) ((a.e+b.e)/|b.v|)

variable {a b : B} {x y : ℝ}

theorem point_covers (q : ℚ) : (point q).covers q := by simp [B.covers,point]

theorem rnd_covers {q e : ℚ} (h : |(q:ℝ)-x| ≤ (e:ℝ)) : (rnd q e).covers x := by
  have hr : |round32 q-q| ≤ if |q| ≤ 1000 then u32q*|q|+eta32q else |round32 q-q| := by
    split
    next hq => exact round32_error q (lt_maxMag hq)
    exact le_rfl
  unfold B.covers rnd
  dsimp only
  rw [Rat.cast_add,add_comm]
  refine (abs_sub_le _ (q:ℝ) _).trans (add_le_add ?_ h)
  exact_mod_cast hr

theorem B.covers.add (ha : a.covers x) (hb : b.covers y) : (a.add b).covers (x+y) := by
  apply rnd_covers
  push_cast
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem B.covers.sub (ha : a.covers x) (hb : b.covers y) : (a.sub b).covers (x-y) := by
  apply rnd_covers
  push_cast
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem product_error (ha : a.covers x) (hb : b.covers y) :
    |(a.v:ℝ)*b.v-x*y| ≤ |(a.v:ℝ)| * b.e + a.e*(|(b.v:ℝ)|+b.e) := by
  rw [show (a.v:ℝ)*b.v-x*y = a.v*((b.v:ℝ)-y)+((a.v:ℝ)-x)*y by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hy : |y| ≤ |(b.v:ℝ)|+b.e := by
    unfold B.covers at hb
    linarith [abs_sub_abs_le_abs_sub y (b.v:ℝ), abs_sub_comm y (b.v:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    (mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha))

theorem B.covers.mul (ha : a.covers x) (hb : b.covers y) : (a.mul b).covers (x*y) := by
  apply rnd_covers
  push_cast
  exact product_error ha hb

theorem B.covers.upper (ha : a.covers x) (hb : b.covers y) :
    (a.upper b).covers (max x y) := by
  unfold covers at *
  simp only [B.upper, Rat.cast_max]
  rw [abs_le] at *
  rcases ha with ⟨ha,ha'⟩
  rcases hb with ⟨hb,hb'⟩
  constructor <;> cases max_choice (a.v:ℝ) b.v <;> cases max_choice x y <;>
    linarith [le_max_left (a.v:ℝ) b.v, le_max_right (a.v:ℝ) b.v, le_max_left x y, le_max_right x y,
      le_max_left (a.e:ℝ) b.e, le_max_right (a.e:ℝ) b.e]

/-- Using |target| ≤ 1 avoids a squared inverse denominator near grazing. -/
theorem ratio_covers (ha : a.covers x) (hb : b.covers y) (h : b.v ≠ 0)
    {z : ℝ} (hz : |z| ≤ 1) (he : x = z*y) : (a.ratio b).covers z := by
  have hd : (b.v:ℝ) ≠ 0 := by exact_mod_cast h
  apply rnd_covers
  push_cast
  rw [div_sub' hd,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [show (a.v:ℝ) - b.v*z = (a.v-x) - z*(b.v-y) by rw [he]; ring]
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hb

def guard32 : ℚ := 2305843/2305843009213693952

/-- Exact branch of the implementation. If the denominator interval overlaps
the optical guard, also budget for a possible change of branch. -/
def guarded (n d : B) : B :=
  if guard32 < d.v then
    let q := n.ratio d
    if 1/10^12 < d.v-d.e then q else ⟨q.v,max q.e |q.v-1|⟩
  else ⟨1, if d.v+d.e ≤ 1/10^12 then 0 else 1⟩

theorem guarded_covers {z : ℝ} (ha : a.covers x) (hb : b.covers y)
    (hz : z ∈ Set.Icc (0:ℝ) 1)
    (he : z = if 1/10^12 < y then x/y else 1) : (guarded a b).covers z := by
  unfold guarded
  have hl := (abs_le.mp hb)
  split
  next h =>
    have hn : b.v ≠ 0 := ne_of_gt (lt_trans (by norm_num [guard32]) h)
    have hh : 1/10^12 < y → (a.ratio b).covers z := by
      intro hy
      apply ratio_covers ha hb hn ((abs_of_nonneg hz.1).trans_le hz.2)
      rw [he, ite_eq_left hy, div_mul_cancel₀ _ (by linarith : y ≠ 0)]
    dsimp only
    split
    next hd =>
      have : (1:ℝ)/10^12 < b.v-(b.e:ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ)).2 hd
      exact hh (by linarith)
    simp only [B.covers,Rat.cast_max]
    by_cases hy : 1/10^12 < y
    · exact le_max_of_le_left (hh hy)
    rw [he,ite_eq_right hy]
    exact le_max_of_le_right (by push_cast; exact le_rfl)
  simp only [B.covers,Rat.cast_one]
  split
  next hd =>
    have : (b.v:ℝ)+b.e ≤ 1/10^12 := by
      simpa using (Rat.cast_le (K := ℝ)).2 hd
    rw [he, ite_eq_right (by linarith : ¬ 1/10^12 < y)]
    simp
  rw [Rat.cast_one, abs_le]
  constructor <;> linarith [hz.1,hz.2]

def airy32 (r u v cs sn : B) : B :=
  let a := (u.mul cs).sub (v.mul sn)
  let b := (u.mul sn).add (v.mul cs)
  let t := r.add a
  let s := (point 1).add (r.mul a)
  let m := r.mul b
  guarded ((t.mul t).add (b.mul b)) ((s.mul s).add (m.mul m))

theorem airy32_covers {r u v cs sn : B} {R U V C S : ℝ}
    (hr : r.covers R) (hu : u.covers U) (hv : v.covers V)
    (hc : cs.covers C) (hs : sn.covers S) (hr1 : R^2 ≤ 1)
    (hz : U^2+V^2 ≤ 1) (hp : C^2+S^2 = 1) :
    (airy32 r u v cs sn).covers
      (airyComplex R (⟨U*C-V*S, U*S+V*C⟩ : ℂ)) := by
  have ha := (hu.mul hc).sub (hv.mul hs)
  have hb := (hu.mul hs).add (hv.mul hc)
  have ht := hr.add ha
  have h1 : (point 1).covers 1 := by simpa using point_covers 1
  have hd := h1.add (hr.mul ha)
  have hm := hr.mul hb
  refine guarded_covers ((ht.mul ht).add (hb.mul hb)) ((hd.mul hd).add (hm.mul hm))
    (airyComplex_guarded_mem _ _ hr1 ?_) ?_
  · simp only [Complex.normSq_apply]
    linear_combination hz + (U^2+V^2)*hp
  simp [airyComplex, Complex.normSq_apply]

theorem one : (point 1).covers 1 := by simp [point,B.covers]

def B.lower (a b : B) : B := ⟨min a.v b.v,max a.e b.e⟩

theorem B.covers.lower (ha : a.covers x) (hb : b.covers y) :
    (a.lower b).covers (min x y) := by
  unfold covers at *
  simp only [B.lower,Rat.cast_min,Rat.cast_max]
  rw [abs_le] at *
  rcases ha with ⟨ha,ha'⟩
  rcases hb with ⟨hb,hb'⟩
  constructor <;> cases min_choice (a.v:ℝ) b.v <;> cases min_choice x y <;>
    linarith [min_le_left (a.v:ℝ) b.v,min_le_right (a.v:ℝ) b.v,min_le_left x y,min_le_right x y,
      le_max_left (a.e:ℝ) b.e,le_max_right (a.e:ℝ) b.e]

def margin32 (f e : B) :=
  let low := fun k => (point 0).upper ((point 1).sub ((point k).mul f))
  let window := (point 0).upper ((point 1).lower
    (((point 12).mul e).lower ((point 2).sub ((point 8).mul e))))
  ((rnd (1/50) 0).add ((point (1/8)).mul (low 25))).add
    (((point (1/8)).mul (low 250)).mul window)

theorem margin32_ok {f e : B} {r E : ℝ} (hf : f.covers r) (he : e.covers E) :
    (margin32 f e).covers (grazingMargin r E) := by
  have hc : (rnd (1/50) 0).covers (1/50) := by apply rnd_covers; norm_num
  have c (k : ℚ) := point_covers k
  unfold grazingMargin margin
  rw [div_eq_inv_mul (max _ _) 8,← one_div]
  unfold margin32
  dsimp only
  have h := (hc.add ((c (1/8)).mul ((c 0).upper (one.sub ((c 25).mul hf))))).add
    (((c (1/8)).mul ((c 0).upper (one.sub ((c 250).mul hf)))).mul
      ((c 0).upper (one.lower (((c 12).mul he).lower ((c 2).sub ((c 8).mul he))))))
  push_cast at h
  exact h

def reserve32 (f a b : B) : B :=
  let ab := a.mul b
  let u := (a.add b).ratio ((point 1).add ab)
  let v := (a.sub b).ratio ((point 1).sub ab)
  let e := (u.mul u).upper (v.mul v)
  let m := margin32 f e
  e.add (m.mul ((point 1).sub e))

def budget32 (f w a b : B) := f.add (w.mul ((reserve32 f a b).sub f))

theorem reserve32_covers {f : B} {r : ℝ} (hf : f.covers r) (ha : a.covers x) (hb : b.covers y) (hx : x^2 < 1) (hy : y^2 < 1)
    (h0 : ((point 1).add (a.mul b)).v ≠ 0)
    (h1 : ((point 1).sub (a.mul b)).v ≠ 0) :
    (reserve32 f a b).covers (envelope x y + grazingMargin r (envelope x y) * (1-envelope x y)) := by
  have he := (envelope_bounds hx hy (le_refl (0:ℝ)) zero_le_one).2
  rw [envelope,max_le_iff] at he
  have hd : (x*y)^2 < 1 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sq_nonneg y)]
  have hplus : 1+x*y ≠ 0 := by intro h; nlinarith
  have hminus : 1-x*y ≠ 0 := by intro h; nlinarith
  have hu := ratio_covers (ha.add hb) (one.add (ha.mul hb)) h0
    (z := (x+y)/(1+x*y)) (by rw [abs_le]; constructor <;> nlinarith [he.1])
    (div_mul_cancel₀ _ hplus).symm
  have hv := ratio_covers (ha.sub hb) (one.sub (ha.mul hb)) h1
    (z := (x-y)/(1-x*y)) (by rw [abs_le]; constructor <;> nlinarith [he.2])
    (div_mul_cancel₀ _ hminus).symm
  have hu' := (hu.mul hu).upper (hv.mul hv)
  simp only [← sq] at hu'
  have hm := margin32_ok hf hu'
  exact hu'.add (hm.mul (one.sub hu'))

def amp32 (a b : B) := (a.sub b).ratio (a.add b)

theorem amp32_covers (ha : a.covers x) (hb : b.covers y) (hx : 0 < x) (hy : 0 < y)
    (h : (a.add b).v ≠ 0) : (amp32 a b).covers (amp x y) := by
  have hh := amp_strict hx hy
  refine ratio_covers (ha.sub hb) (ha.add hb) h ?_ ?_
  · rw [abs_le]; constructor <;> nlinarith
  exact (div_mul_cancel₀ _ (add_pos hx hy).ne').symm

theorem budget32_covers {f w : B} {r k nf : ℝ} (hf : f.covers r) (hw : w.covers k)
    (ha : a.covers (amp 1 nf)) (hb : b.covers (amp nf (indexOfF0 r)))
    (hr : 0 ≤ r) (hr1 : r < 1) (hn : 0 < nf)
    (h0 : ((point 1).add (a.mul b)).v ≠ 0)
    (h1 : ((point 1).sub (a.mul b)).v ≠ 0) :
    (budget32 f w a b).covers (budget r nf k) := by
  have ht : Real.sqrt r < 1 := by nlinarith [Real.sq_sqrt hr]
  have hd := sub_pos.mpr ht
  have hi : 0 < indexOfF0 r := by unfold indexOfF0; positivity
  have he := reserve32_covers hf ha hb (amp_strict zero_lt_one hn) (amp_strict hn hi) h0 h1
  exact hf.add (hw.mul (he.sub hf))

def through32 (α μ f : ℚ) := max 0 (round32 (1-albedoUpper32 α f μ))

/-- The split sum is affine before the ramp and cap. Use the actual endpoint
difference and the rounded residual at the computed budget. -/
def energyError (α μ : ℚ) (f : B) :=
  |through32 α μ f.v - (1-albedoUpperQ α f.v μ)| +
    f.e * |aUpperQ μ α - bCornerQ μ α μ|

private theorem max_error (x y k : ℝ) : |max k x - max k y| ≤ |x-y| := by
  rcases le_total k x with hx|hx <;> rcases le_total k y with hy|hy <;>
    simp only [max_eq_right, max_eq_left, hx, hy] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

private theorem cap_error (x y k : ℝ) :
    |min 1 (max k x) - min 1 (max k y)| ≤ |x-y| := by
  have h := max_error (-(max k x)) (-(max k y)) (-1)
  have hm (t : ℝ) : max (-1) (-t) = -min 1 t := by
    rcases le_total 1 t with hl | hl
    · rw [min_eq_left hl, max_eq_left (neg_le_neg hl)]
    rw [min_eq_right hl,max_eq_right (neg_le_neg hl)]
  rw [hm, hm, neg_sub_neg, neg_sub_neg, abs_sub_comm (max k y), abs_sub_comm (min 1 (max k y))] at h
  exact h.trans (max_error _ _ _)

theorem through_error (α μ : ℚ) (hf : a.covers x) :
    |(through32 α μ a.v : ℝ) - (1-albedoUpper α x μ)| ≤ (energyError α μ a : ℝ) := by
  unfold energyError
  push_cast [albedoUpperQ_cast,aUpperQ_cast,bCornerQ_cast]
  refine (abs_sub_le _ (1-albedoUpper α a.v μ) _).trans (add_le_add le_rfl ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  unfold albedoUpper bUpper
  split
  · refine (cap_error _ _ _).trans ?_
    rw [show (a.v:ℝ)*aUpper μ α + (1-a.v)*bCorner μ α μ -
      (x*aUpper μ α + (1-x)*bCorner μ α μ) =
      (a.v-x)*(aUpper μ α-bCorner μ α μ) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  rw [sub_self,abs_zero]
  exact mul_nonneg ((abs_nonneg _).trans hf) (abs_nonneg _)

theorem film_energy32 (α μ : ℚ) (hf : a.covers x) {top base : ℝ}
    (ht : top ≤ albedoUpper α x μ) (hb : base ≤ 1) :
    top + (through32 α μ a.v : ℝ)*base ≤ 1 + (energyError α μ a : ℝ) := by
  have he := (abs_le.mp (through_error α μ hf)).2
  have hn : (0:ℝ) ≤ through32 α μ a.v := by exact_mod_cast (le_max_left 0 _ : 0 ≤ through32 α μ a.v)
  linarith [mul_le_of_le_one_right hn hb]


def clip (a : B) : B := ⟨clamp01Q a.v, a.e⟩

theorem clip_covers (ha : a.covers x) (hx : x ∈ Set.Icc (0:ℝ) 1) : (clip a).covers x := by
  unfold B.covers clip clamp01Q
  dsimp only
  push_cast
  rw [max_min_distrib_left, max_eq_right zero_le_one]
  have h := cap_error a.v x 0
  rw [max_eq_right hx.1,min_eq_right hx.2] at h
  exact h.trans ha

def unpolarized32 (a b : B) := clip ((point (1/2)).mul (a.add b))

theorem unpolarized32_covers (ha : a.covers x) (hb : b.covers y)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (unpolarized32 a b).covers (unpolarizedFilmPower x y) := by
  refine clip_covers (a := (point (1/2)).mul (a.add b)) ?_ (unpolarizedFilmPower_range _ _ hx hy)
  rw [show unpolarizedFilmPower x y = (2:ℝ)⁻¹*(x+y) by unfold unpolarizedFilmPower; ring]
  have h : (point (1/2)).covers (2:ℝ)⁻¹ := by simp [point, B.covers]
  exact h.mul (ha.add hb)

end MtlxSpec.Extension.LightBsdfFilm.F32
