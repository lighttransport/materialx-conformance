import MtlxSpec.Extension.LightBsdfFilmNested

/-! EXT-SUPPORT: EXT-004 — real transfer matrices of dielectric stacks.
The off-diagonal entries are multiplied by minus i. -/
namespace MtlxSpec.Extension.LightBsdfFilm.Stack
set_option autoImplicit false
structure Matrix where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def product (x y : Matrix) : Matrix :=
  ⟨x.a*y.a-x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.d*y.d-x.c*y.b⟩

def det (x : Matrix) := x.a*x.d+x.b*x.c
def reverse (x : Matrix) : Matrix := ⟨x.d,x.b,x.c,x.a⟩
def series : List Matrix → Matrix
  | [] => ⟨1,0,0,1⟩
  | x::xs => product x (series xs)

theorem determinant (x y : Matrix) : det (product x y) = det x * det y := by
  unfold det product
  dsimp
  ring

theorem passive (xs : List Matrix) (h : ∀ x ∈ xs, 0 ≤ det x) : 0 ≤ det (series xs) := by
  induction xs with
  | nil => norm_num [series,det]
  | cons x xs ih =>
    rw [series,determinant]
    exact mul_nonneg (h x (by simp)) (ih (fun t ht => h t (by simp [ht])))

def numerator (x : Matrix) (u v : ℝ) := (u*x.a-v*x.d)^2+(u*v*x.b-x.c)^2
def denominator (x : Matrix) (u v : ℝ) := (u*x.a+v*x.d)^2+(u*v*x.b+x.c)^2

theorem gap (x : Matrix) (u v : ℝ) :
    denominator x u v - numerator x u v = 4*u*v*det x := by
  unfold denominator numerator det
  ring

theorem reciprocal (x : Matrix) (u v : ℝ) :
    numerator (reverse x) v u = numerator x u v ∧
    denominator (reverse x) v u = denominator x u v := by
  unfold numerator denominator reverse
  dsimp
  constructor <;> ring

theorem power_le_one (xs : List Matrix) (h : ∀ x ∈ xs, 0 ≤ det x)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hd : 0 < denominator (series xs) u v) :
    numerator (series xs) u v / denominator (series xs) u v ≤ 1 := by
  rw [div_le_one hd, ← sub_nonneg,gap]
  exact mul_nonneg (by positivity) (passive xs h)

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Squared modulus for an
admittance v + i w, with the sign selecting denominator or numerator. -/
def terminal (m : Matrix) (u v w sign : ℝ) : ℝ :=
  (u*(m.a+m.b*w) + sign*(m.d*v))^2 + (-u*m.b*v + sign*(m.d*w-m.c))^2

theorem terminal_real (m : Matrix) (u v : ℝ) :
    terminal m u v 0 1 = denominator m u v ∧
    terminal m u v 0 (-1) = numerator m u v := by
  unfold terminal denominator numerator
  constructor <;> ring

theorem terminal_gap (m : Matrix) (u v w : ℝ) :
    terminal m u v w 1 - terminal m u v w (-1) = 4*u*v*det m := by
  unfold terminal det
  ring

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Zero denominator returns one. -/
noncomputable def reflectance (m : Matrix) (u v w : ℝ) : ℝ :=
  let d := terminal m u v w 1
  if 0 < d then terminal m u v w (-1) / d else 1

theorem terminal_passive (m : Matrix) (u v w : ℝ) (hm : 0 ≤ det m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : reflectance m u v w ∈ Set.Icc (0:ℝ) 1 := by
  unfold reflectance
  dsimp only
  split
  next hd =>
    refine ⟨div_nonneg (by unfold terminal; positivity) hd.le, (div_le_one hd).mpr ?_⟩
    rw [← sub_nonneg, terminal_gap]
    positivity
  exact ⟨zero_le_one, le_rfl⟩

/-- The p terminal divides the normal wave by the squared complex index.
The root identities imply passivity even if the real permittivity is negative. -/
theorem dual_passive (qr qi er ei t : ℝ) (hr : 0 ≤ qr) (ht : 0 ≤ t)
    (hre : er = qr^2 - qi^2 + t) (him : ei = 2*qr*qi) :
    0 ≤ (qr*er+qi*ei)/(er^2+ei^2) := by
  apply div_nonneg _ (by positivity)
  rw [hre, him, show qr*(qr^2-qi^2+t)+qi*(2*qr*qi) = qr*(qr^2+qi^2+t) by ring]
  positivity

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Common division after each layer. -/
noncomputable def normalize (m : Matrix) (scale : ℝ) : Matrix :=
  ⟨m.a/scale, m.b/scale, m.c/scale, m.d/scale⟩

theorem normalize_det (m : Matrix) (s : ℝ) : det (normalize m s) = det m / s^2 := by
  simp only [normalize, det, div_mul_div_comm, ← add_div, sq]

theorem normalize_terminal (m : Matrix) (s u v w sign : ℝ) :
    terminal (normalize m s) u v w sign = terminal m u v w sign / s^2 := by
  unfold normalize terminal
  dsimp
  simp only [div_eq_mul_inv]
  ring

theorem normalize_power (m : Matrix) (s u v w : ℝ) (hs : s ≠ 0) :
    reflectance (normalize m s) u v w = reflectance m u v w := by
  simp only [reflectance, normalize_terminal, div_pos_iff_of_pos_right (sq_pos_of_ne_zero hs),
    div_div_div_cancel_right₀ (pow_ne_zero 2 hs)]

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Accumulate in traversal order.
Each layer carries the scale selected after its multiplication. -/
noncomputable def walk (m : Matrix) : List (Matrix × ℝ) → Matrix
  | [] => m
  | (x,s)::xs => walk (normalize (product m x) s) xs

theorem walk_passive (xs : List (Matrix × ℝ)) (m : Matrix) (hm : 0 ≤ det m)
    (h : ∀ p ∈ xs, 0 ≤ det p.1) : 0 ≤ det (walk m xs) := by
  induction xs generalizing m with
  | nil => exact hm
  | cons p xs ih =>
    obtain ⟨x,s⟩ := p
    rw [walk]
    apply ih
    · rw [normalize_det, determinant]
      exact div_nonneg (mul_nonneg hm (h (x,s) (by simp))) (sq_nonneg _)
    · exact fun p hp => h p (by simp [hp])

/-- The dual polarization scales the two off-diagonal terms inversely. -/
theorem layer_det (u v q2 f : ℝ) (hf : f ≠ 0) :
    det ⟨u,v*f,v*q2/f,u⟩ = u^2 + v^2*q2 := by
  simp only [det]
  field_simp

theorem propagating_det (phase q : ℝ) (hq : q ≠ 0) :
    Real.cos phase ^ 2 + (Real.sin phase / q)^2 * q^2 = 1 := by
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hq), add_comm, Real.sin_sq_add_cos_sq]

/-- The cosh-scaled layer also admits the thick limit e = 0. -/
theorem evanescent_det (e q : ℝ) (he : 0 ≤ e) (hq : 0 < q) :
    1^2 + ((1-e)/((1+e)*q))^2 * (-(q^2)) = 4*e/(1+e)^2 := by
  have h : 0 < 1 + e := by positivity
  field_simp
  ring

/-- The linear small-turn approximation is passive on either side of critical
incidence when the absolute phase is at most one radian. -/
theorem small_det (v q2 : ℝ) (h : v^2 * |q2| ≤ 1) : 0 ≤ 1^2 + v^2*q2 := by
  have := mul_le_mul_of_nonneg_left (neg_le_abs q2) (sq_nonneg v)
  linarith

end MtlxSpec.Extension.LightBsdfFilm.Stack
