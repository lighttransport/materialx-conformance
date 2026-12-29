import MtlxSpec.Extension.LightBsdfFilmStack32

/-! EXT-SUPPORT: EXT-004 — propagation of binary32 enclosures through
LightRT's normalized transfer matrix walk. Scale the reference by the
same computed factor at each step, which preserves final reflectance. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open Stack
set_option autoImplicit false
set_option maxHeartbeats 800000

structure Mat32 where
  a : B
  b : B
  c : B
  d : B

def Mat32.encloses (x : Mat32) (m : Matrix) : Prop :=
  x.a.covers m.a ∧ x.b.covers m.b ∧ x.c.covers m.c ∧ x.d.covers m.d

/-- SPEC: LightRT lightbsdf.h lb_stack_power, separate rounding. -/
def Mat32.mul (x y : Mat32) : Mat32 :=
  ⟨(x.a.mul y.a).sub (x.b.mul y.c), (x.a.mul y.b).add (x.b.mul y.d),
   (x.c.mul y.a).add (x.d.mul y.c), (x.d.mul y.d).sub (x.c.mul y.b)⟩

theorem Mat32.mul_ok {x y : Mat32} {m n : Matrix} (hx : x.encloses m)
    (hy : y.encloses n) : (x.mul y).encloses (product m n) := by
  obtain ⟨a,b,c,d⟩ := hx
  obtain ⟨e,f,g,h⟩ := hy
  exact ⟨(a.mul e).sub (b.mul g), (a.mul f).add (b.mul h),
    (c.mul e).add (d.mul g), (d.mul h).sub (c.mul f)⟩

def Mat32.scale (x : Mat32) := max (max |x.a.v| |x.b.v|) (max |x.c.v| |x.d.v|)

def B.rescale (a : B) (s : ℚ) := rnd (a.v/s) (a.e/s)

theorem B.rescale_ok {a : B} {x : ℝ} {s : ℚ} (ha : a.covers x) (hs : 0 < s) :
    (a.rescale s).covers (x/s) := by
  have h : (0:ℝ) < s := by exact_mod_cast hs
  apply rnd_covers
  rw [Rat.cast_div, Rat.cast_div, ← sub_div, abs_div, abs_of_pos h]
  exact div_le_div_of_nonneg_right ha h.le

def Mat32.rescale (x : Mat32) (s : ℚ) : Mat32 :=
  ⟨x.a.rescale s, x.b.rescale s, x.c.rescale s, x.d.rescale s⟩

theorem Mat32.rescale_ok {x : Mat32} {m : Matrix} {s : ℚ} (hx : x.encloses m)
    (hs : 0 < s) : (x.rescale s).encloses (normalize m s) := by
  obtain ⟨a,b,c,d⟩ := hx
  exact ⟨B.rescale_ok a hs,B.rescale_ok b hs,B.rescale_ok c hs,B.rescale_ok d hs⟩

theorem fold_scale (xs : List Matrix) (m : Matrix) (s : ℝ) :
    xs.foldl product (normalize m s) = normalize (xs.foldl product m) s := by
  induction xs generalizing m with
  | nil => rfl
  | cons n ns ih =>
    have step : product (normalize m s) n = normalize (product m n) s := by
      unfold Stack.normalize product
      dsimp
      congr 1 <;> ring
    simp only [List.foldl_cons, step, ih]

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Omit inactive layers and
supply the remaining matrices in traversal order. A collapsed matrix
triggers the renderer's early unit return and a full error radius. -/
def trace32 (u v w : B) (x : Mat32) : List Mat32 → B
  | [] => stack32 x.a x.b x.c x.d u v w
  | y::ys =>
    let m := x.mul y
    if 0 < m.scale then trace32 u v w (m.rescale m.scale) ys else ⟨1,1⟩

theorem trace32_covers {u v w : B} {U V W : ℝ} (hu : u.covers U) (hv : v.covers V)
    (hw : w.covers W) (hU : 0 ≤ U) (hV : 0 ≤ V)
    {xs : List Mat32} {ms : List Matrix} (h : List.Forall₂ Mat32.encloses xs ms)
    {x : Mat32} {m : Matrix} (hx : x.encloses m) (hd : 0 ≤ det (ms.foldl product m)) :
    (trace32 u v w x xs).covers (reflectance (ms.foldl product m) U V W) := by
  induction h generalizing m x with
  | nil =>
    exact stack32_covers hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hu hv hw hd hU hV
  | @cons y n ys ns hy _ ih =>
    simp only [trace32, List.foldl_cons]
    split
    next hs =>
      have he := Mat32.rescale_ok (Mat32.mul_ok hx hy) hs
      have hp : (0:ℝ) < (x.mul y).scale := by exact_mod_cast hs
      have hr := ih he (by
        rw [fold_scale, normalize_det]
        exact div_nonneg hd (sq_nonneg _))
      rwa [fold_scale, normalize_power _ _ _ _ _ hp.ne'] at hr
    have ht := terminal_passive _ _ _ W hd hU hV
    simp only [B.covers, Rat.cast_one, abs_le]
    change -1 ≤ 1 - reflectance (ns.foldl product (product m n)) U V W ∧ _
    simp only [List.foldl_cons] at ht
    constructor <;> linarith [ht.1, ht.2]

/- Two s-polarized quarter waves, indices 2 and 3/2 over 1+i. The
second off-diagonal 2/3 is itself a rounded input. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem two_layer_certificate :
    let I : Mat32 := ⟨point 1,point 0,point 0,point 1⟩
    let m : Mat32 := ⟨point 0,point (1/2),point 2,point 0⟩
    let n : Mat32 := ⟨point 0,rnd (2/3) 0,point (3/2),point 0⟩
    let r := trace32 (point 1) (point 1) (point 1) I [m,n]
    |r.v - 305/881| ≤ r.e ∧ r.e ≤ 1/10000 := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
