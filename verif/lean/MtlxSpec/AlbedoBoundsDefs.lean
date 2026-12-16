import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-! Small definitions of the albedo certificate that the Rocq table run evaluates. They sit in
their own module so that `AlbedoCellNumbers` and `Gen/AlbedoRocqNumbers.lean` do not import the
long chain of proofs that uses them. -/
namespace MtlxSpec.Certified

structure IntegralBounds where
  lower : Rat
  upper : Rat
  deriving Repr, DecidableEq

def IntegralBounds.add (a b : IntegralBounds) : IntegralBounds :=
  ⟨a.lower+b.lower,a.upper+b.upper⟩

def IntegralBounds.Contains (b : IntegralBounds) (x : ℝ) : Prop :=
  (b.lower:ℝ) ≤ x ∧ x ≤ (b.upper:ℝ)

theorem IntegralBounds.add_sound (a b : IntegralBounds) (x y : ℝ)
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [IntegralBounds.Contains,IntegralBounds.add,Rat.cast_add] at *
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

/-- Computable conservative floor on an eta interval. A slab crossing one
has no positive universal Fresnel floor. -/
def rationalFresnelFloor (lo hi : Rat) : Rat :=
  if 1 ≤ lo then ((lo-1)/(hi+1))^2/2
  else if 0 ≤ hi ∧ hi ≤ 1 then ((1-hi)/(hi+1))^2/2
  else 0

abbrev RationalAlbedoParameters := Fin 3 → IntegralBounds

/-- The analytic floor is enabled only when the parameter box guarantees a
unit physical view; other boxes retain the proved zero floor. -/
def albedoParameterFresnelFloor (params : Fin 3 → IntegralBounds) : Rat :=
  if (params 0).upper ≤ 1 then rationalFresnelFloor (params 2).lower (params 2).upper else 0

end MtlxSpec.Certified
