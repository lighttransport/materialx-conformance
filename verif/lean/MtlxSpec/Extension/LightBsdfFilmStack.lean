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

end MtlxSpec.Extension.LightBsdfFilm.Stack
