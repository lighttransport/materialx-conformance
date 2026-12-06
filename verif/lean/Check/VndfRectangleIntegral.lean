import MtlxSpec.VndfRectangleIntegral
open MtlxSpec.Certified MtlxSpec.Binary32 MeasureTheory intervalIntegral

example : uvRectangleIntegral (fun u v => u*v) 0 1 0 1=(1:ℝ)/4 := by
  have hi (u : ℝ) : (∫ v in (0:ℝ)..1, u*v)=u/2 := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  unfold uvRectangleIntegral
  simp_rw [hi]
  rw [intervalIntegral.integral_div,integral_id]
  norm_num

example : uvRectangleIntegral (fun _ _ => (1:ℝ)) (1/8) (3/8) (1/4) (3/4)=1/8 := by
  norm_num [uvRectangleIntegral]

def main : IO Unit := do
  let mut checked := 0
  for n in [1,2,4,8] do
    let mut cells : List IntegralBounds := []
    let mut areaSum : Rat := 0
    let mut exactSum : Rat := 0
    for i in List.range n do
      for j in List.range n do
        let a : Rat := i/n
        let b : Rat := (i+1)/n
        let c : Rat := j/n
        let d : Rat := (j+1)/n
        let area := (b-a)*(d-c)
        let bounds : IntegralBounds := ⟨area*a*c,area*b*d⟩
        let actual := (b*b-a*a)*(d*d-c*c)/4
        let fixed := FixedIntegralBounds.ofRational bounds
        unless fixed.toRational.lower≤actual && actual≤fixed.toRational.upper do
          throw (IO.userError "polynomial rectangle integral escaped fixed bounds")
        IO.println s!"R {n} {i} {j} {fixed.lower} {fixed.upper}"
        cells := bounds::cells
        areaSum := areaSum+area
        exactSum := exactSum+actual
        checked := checked+1
    let total := fixedSum cells
    unless areaSum==1 && exactSum==1/4 && total.toRational.lower≤1/4 && (1:Rat)/4≤total.toRational.upper do
      throw (IO.userError "rectangle partition sum failed")
    IO.println s!"S {n} {total.lower} {total.upper}"
  let zero : IntegralBounds := ⟨0,0⟩
  unless (fixedSum [zero]).toRational.lower==0 && (fixedSum [zero]).toRational.upper==0 do
    throw (IO.userError "zero-area contribution changed sum")
  IO.println s!"PASS: rectangle integral cells={checked}, partitions=4, zero-area=1"
