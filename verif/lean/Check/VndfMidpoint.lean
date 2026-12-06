import MtlxSpec.VndfMidpoint
open MtlxSpec.Certified MtlxSpec.Binary32 MeasureTheory Set intervalIntegral

example (a b : ℝ) (hab : a≤b) :
    |(∫ x in a..b, x^2)-(b-a)*((a+b)/2)^2|≤(b-a)^3/12 := by
  have ht (x : ℝ) (_hx : x∈Icc a b) :
      |x^2-(((a+b)/2)^2+(2*((a+b)/2))*(x-(a+b)/2))|≤2/2*(x-(a+b)/2)^2 := by
    have he : x^2-(((a+b)/2)^2+(2*((a+b)/2))*(x-(a+b)/2))=(x-(a+b)/2)^2 := by ring
    rw [he,abs_of_nonneg (sq_nonneg _)]
    norm_num
  have he := midpoint_taylor_integral_error (fun x => x^2) a b (2*((a+b)/2)) 2 hab
    ((continuous_id.pow 2).intervalIntegrable a b) ht
  convert he using 1 <;> ring

def main : IO Unit := do
  let mut checked := 0
  for n in [1,2,4,8,32] do
    let mut cells : List IntegralBounds := []
    for i in List.range n do
      for j in List.range n do
        let a : Rat := i/n
        let b : Rat := (i+1)/n
        let c : Rat := j/n
        let d : Rat := (j+1)/n
        let mu := (a+b)/2
        let mv := (c+d)/2
        let center := (mu^2+mv^2)/2
        let some band := rationalRealBand center 0 | throw (IO.userError "midpoint band rejected")
        let bounds := midpointRectangleBounds band a b c d 1 1
        let actual := ((b^3-a^3)*(d-c)+(d^3-c^3)*(b-a))/6
        let fixed := FixedIntegralBounds.ofRational bounds
        unless bounds.lower≤actual && actual≤bounds.upper && fixed.toRational.lower≤actual && actual≤fixed.toRational.upper do
          throw (IO.userError "quadratic midpoint integral escaped bounds")
        cells := bounds::cells
        checked := checked+1
        IO.println s!"M {n} {i} {j} {band.lower} {band.upper} {fixed.lower} {fixed.upper}"
    let total := fixedSum cells
    unless total.toRational.lower≤1/3 && (1:Rat)/3≤total.toRational.upper do
      throw (IO.userError "composite midpoint accumulation failed")
    let accepted := decide total.widthAccepted
    unless accepted==(n==32) do throw (IO.userError "composite midpoint precision classification failed")
    IO.println s!"T {n} {total.lower} {total.upper} {accepted}"
  IO.println s!"PASS: midpoint polynomial cells={checked}, partitions=5, final width<=2e-4 verified"
