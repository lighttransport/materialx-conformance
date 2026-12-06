import MtlxSpec.SecondJetBounds

/-! Whole-cell analytic radius jet refinement with outward interval arithmetic.
SPEC: MaterialX.PBRSpec.md L319-350
Value, first and second derivative formulas use the actual stretched-Z and
height bands. Accepted formulas enclose every real point, not sampled extrema.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def capRadiusAnalyticExpressions : SecondJetExpressions :=
  let scale := Expr.add exprOne (.var 0)
  let z := Expr.sub exprOne (.mul scale (.var 1))
  let radius := Expr.sqrt (.sub exprOne (exprSquare z))
  ⟨radius,.divide (.mul scale z) radius,
    .divide (.neg (exprSquare scale)) (.mul (exprSquare radius) radius)⟩

def analyticCapRadiusJetBox (sl sh : Rat) (j0 j1 : Nat) : Option SecondJetBox := do
  let s ← rationalRealBand ((sl+sh)/2) ((sh-sl)/2)
  let v ← rationalRealBand (((j0:Rat)+j1)/33554432) (((j1:Rat)-j0)/33554432)
  evaluateSecondJetBoxMemo capRadiusAnalyticExpressions (fun i => if i=0 then s else v)

theorem analyticCapRadiusJetBox_sound (sl sh : Rat) (j0 j1 : Nat) (out : SecondJetBox)
    (h : analyticCapRadiusJetBox sl sh j0 j1=some out) (s v : ℝ)
    (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ))
    (hv0 : (j0:ℝ)/16777216≤v) (hv1 : v≤(j1:ℝ)/16777216) :
    out.ContainsAt (RealSecondJet.capRadius s) v := by
  unfold analyticCapRadiusJetBox at h
  obtain ⟨sb,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vb,hv,h⟩ := bindSome_exists _ _ _ h
  rw [evaluateSecondJetBoxMemo_eq] at h
  have hsb := rationalRealBand_sound _ _ _ hs s (by push_cast;apply abs_le.mpr;constructor <;> linarith)
  have hvb := rationalRealBand_sound _ _ _ hv v (by push_cast;apply abs_le.mpr;constructor <;> linarith)
  have he := evaluateSecondJetBox_sound capRadiusAnalyticExpressions (fun i => if i=0 then sb else vb)
    (fun i => if i=0 then s else v)
    (fun i => by split_ifs <;> assumption) out h
  simpa [SecondJetBox.ContainsAt,RealSecondJet.capRadius,capRadiusAnalyticExpressions,Expr.real,
    exprOne_real,exprSquare,capRadiusReal,capRadiusFirst,capRadiusSecond,capZ_eq,pow_succ] using he

def SecondJetBox.intersect (a b : SecondJetBox) : SecondJetBox :=
  ⟨intersectIdealEnclosures a.value b.value,intersectIdealEnclosures a.first b.first,
    intersectIdealEnclosures a.second b.second⟩

theorem SecondJetBox.intersect_sound (a b : SecondJetBox) (f : RealSecondJet) (x : ℝ)
    (ha : a.ContainsAt f x) (hb : b.ContainsAt f x) : (a.intersect b).ContainsAt f x :=
  ⟨intersectIdealEnclosures_sound _ _ _ ha.1 hb.1,
    intersectIdealEnclosures_sound _ _ _ ha.2.1 hb.2.1,
    intersectIdealEnclosures_sound _ _ _ ha.2.2 hb.2.2⟩

end MtlxSpec.Certified
