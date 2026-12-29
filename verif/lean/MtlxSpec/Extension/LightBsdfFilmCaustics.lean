import MtlxSpec.Extension.LightBsdfSpectralCurve

/-! EXT-SUPPORT: EXT-004 — finite wavelength estimators for film caustics.
All lanes refer to the same wavelength set at a gather. The expectation below
averages over a uniform choice of the first lane, with its sampling weight
already in the contribution. It does not assert a property of the RNG. -/
namespace MtlxSpec.Extension.LightBsdfFilm
open MtlxSpec.LightBsdfSpectral
set_option autoImplicit false

def needsHero (base coat : Bool) (trans weight thickness : ℚ) : Bool :=
  base || coat || decide (0 < trans ∧ 0 < weight ∧ 0 < thickness)

theorem opaque_packet (w d : ℚ) : needsHero false false 0 w d = false := by
  simp [needsHero]

theorem glass_hero {t w d : ℚ} (ht : 0 < t) (hw : 0 < w) (hd : 0 < d) :
    needsHero false false t w d = true := by simp [needsHero, ht, hw, hd]

theorem disabled_packet (t w d : ℚ) (h : w = 0 ∨ d = 0) :
    needsHero false false t w d = false := by
  rcases h with rfl | rfl <;> simp [needsHero]

theorem dispersion_hero (b c : Bool) (h : b || c) (t w d : ℚ) :
    needsHero b c t w d = true := by simp only [needsHero,h,Bool.true_or]

abbrev Packet := Fin 3 → ℝ
structure Particle where
  mono : Bool
  power : Packet
  before : ℝ

noncomputable section

def selectLane (mono : Bool) (x : Packet) : Packet :=
  if mono then ![3*x 0, 0, 0] else x

def collapse (need : Bool) (p : Particle) : Particle :=
  if need && !p.mono then ⟨true, selectLane true p.power, 3*p.before⟩ else p

theorem collapse_once (p : Particle) (next : Bool) :
    collapse next (collapse true p) = collapse true p := by
  cases p with
  | mk m x b => cases m <;> cases next <;> rfl

theorem collapse_noop (p : Particle) : collapse false p = p := rfl

theorem roulette_ratio (p : Particle) (hm : p.mono = false) :
    (collapse true p).power 0 / (collapse true p).before = p.power 0 / p.before := by
  simp [collapse, hm, selectLane, mul_div_mul_left]

def mean (x : Packet) := (∑ i, x i)/3

theorem mean_select (x : Packet) : mean (selectLane true x) = x 0 := by
  simp [mean, Fin.sum_univ_succ, selectLane]

/-- The view and light ends share their hero wavelength. When both have
already compensated it, the gather divides the product by three. -/
def gather (v l : Bool) (x y : Packet) :=
  mean fun i => selectLane v x i * selectLane l y i / (if v && l then 3 else 1)

theorem gather_normalization (v l : Bool) (x y : Packet) :
    gather v l x y = if v || l then x 0*y 0 else mean (fun i => x i*y i) := by
  cases v <;> cases l <;> simp [gather, mean, selectLane, Fin.sum_univ_succ] <;> ring

theorem hero_permutation (x : Packet) (π : Equiv.Perm (Fin 3)) :
    mean (fun i => mean (selectLane true (fun j => x (π i + j)))) = mean x := by
  simp only [mean_select, add_zero]
  exact congrArg (fun s : ℝ => s/3) (Equiv.sum_comp π x)

def reflected (p x : Packet) := mean (fun i => p i*x i)

theorem branch_expectation (p x y : Packet) :
    mean (fun i => p i * mean (selectLane true (fun j => x (i+j))) +
      (1-p i) * mean (selectLane true (fun j => y (i+j)))) =
    reflected p x + reflected (fun i => 1-p i) y := by
  simp only [mean_select, add_zero]
  simp only [reflected, mean, Finset.sum_add_distrib, add_div]

/-- A uniform hero still biases the other lanes if all use its branch.
Here the only nonzero contribution is precisely the lane with no reflection. -/
theorem shared_branch_bias :
    let p : Packet := ![0,1,1]
    let x : Packet := ![1,0,0]
    reflected p x = 0 ∧ mean (fun i => p i * mean x) = 2/9 := by
  norm_num [reflected, mean, Fin.sum_univ_succ]

end
end MtlxSpec.Extension.LightBsdfFilm
