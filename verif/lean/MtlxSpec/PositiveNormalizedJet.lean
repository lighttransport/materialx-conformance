import MtlxSpec.AnalyticCapRadiusJet

/-! Dependency-aware positive normalized-component value refinement.
SPEC: MaterialX.PBRSpec.md L319-350
Only the value field is tightened. Previously certified derivative boxes are
retained; unresolved signs or failed upper-bound checks keep the old box.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def refinePositiveNormalizedJetUpper (xb yb zb : Enclosure) (original : SecondJetBox) : SecondJetBox :=
  match positiveNormalizedUpper xb yb zb with
  | none => original
  | some upper =>
    ⟨intersectIdealEnclosures original.value ⟨original.value.lower,upper.upper⟩,
      original.first,original.second⟩

theorem refinePositiveNormalizedJetUpper_sound (xb yb zb : Enclosure) (original : SecondJetBox)
    (f : RealSecondJet) (t x y z : ℝ) (hb : original.ContainsAt f t)
    (hx : xb.Contains x) (hy : yb.Contains y) (hz : zb.Contains z)
    (he : f.value t=z/Real.sqrt (x^2+y^2+z^2)) :
    (refinePositiveNormalizedJetUpper xb yb zb original).ContainsAt f t := by
  unfold refinePositiveNormalizedJetUpper
  cases hu : positiveNormalizedUpper xb yb zb with
  | none => exact hb
  | some upper =>
    have hs := positiveNormalizedUpper_sound xb yb zb upper hu x y z hx hy hz
    have hu : (Enclosure.mk original.value.lower upper.upper).Contains (f.value t) :=
      ⟨⟨hb.1.1.1,hs.1.2⟩,hb.1.2.1,by rw [he];exact hs.2⟩
    exact ⟨intersectIdealEnclosures_sound _ _ _ hb.1 hu,hb.2⟩

def refinePositiveNormalizedJetLower (xb yb zb : Enclosure) (original : SecondJetBox) : SecondJetBox :=
  match positiveNormalizedLower xb yb zb with
  | none => original
  | some lower =>
    ⟨intersectIdealEnclosures original.value ⟨lower.lower,original.value.upper⟩,
      original.first,original.second⟩

theorem refinePositiveNormalizedJetLower_sound (xb yb zb : Enclosure) (original : SecondJetBox)
    (f : RealSecondJet) (t x y z : ℝ) (hb : original.ContainsAt f t)
    (hx : xb.Contains x) (hy : yb.Contains y) (hz : zb.Contains z)
    (he : f.value t=z/Real.sqrt (x^2+y^2+z^2)) :
    (refinePositiveNormalizedJetLower xb yb zb original).ContainsAt f t := by
  unfold refinePositiveNormalizedJetLower
  cases hl : positiveNormalizedLower xb yb zb with
  | none => exact hb
  | some lower =>
    have hs := positiveNormalizedLower_sound xb yb zb lower hl x y z hx hy hz
    have hl : (Enclosure.mk lower.lower original.value.upper).Contains (f.value t) :=
      ⟨⟨hs.1.1,hb.1.1.2⟩,by rw [he];exact hs.2,hb.1.2.2⟩
    exact ⟨intersectIdealEnclosures_sound _ _ _ hb.1 hl,hb.2⟩

def refinePositiveNormalizedJet (xb yb zb : Enclosure) (original : SecondJetBox) : SecondJetBox :=
  refinePositiveNormalizedJetLower xb yb zb (refinePositiveNormalizedJetUpper xb yb zb original)

theorem refinePositiveNormalizedJet_sound (xb yb zb : Enclosure) (original : SecondJetBox)
    (f : RealSecondJet) (t x y z : ℝ) (hb : original.ContainsAt f t)
    (hx : xb.Contains x) (hy : yb.Contains y) (hz : zb.Contains z)
    (he : f.value t=z/Real.sqrt (x^2+y^2+z^2)) :
    (refinePositiveNormalizedJet xb yb zb original).ContainsAt f t :=
  refinePositiveNormalizedJetLower_sound xb yb zb _ f t x y z
    (refinePositiveNormalizedJetUpper_sound xb yb zb original f t x y z hb hx hy hz he) hx hy hz he

end MtlxSpec.Certified
