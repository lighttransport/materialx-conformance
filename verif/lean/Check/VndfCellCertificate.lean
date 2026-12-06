import MtlxSpec.VndfCellRationalBound
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  let mut samples := 0
  for s in ([(0:Rat),1/10,1/2,1] : List Rat) do
    for cell in List.range 64 do
      let j0 := cell*262144
      let j1 := min ((cell+1)*262144-1) 16777152
      match certifyCapCell s s j0 j1 with
      | none => rejected := rejected+1
      | some c =>
        accepted := accepted+1
        unless checkCapCell s s j0 j1 c.heightBound c.radialMargin do
          throw (IO.userError "factory returned invalid certificate")
        for j in [j0,(j0+j1)/2,j1] do
          let z := capHeightQ s ((j:Rat)/16777216)
          unless c.radialMargin>0 && c.radialMargin^2≤1-z^2 && capCellLengthQ j1>0 do
            throw (IO.userError "sample violates accepted cell margin")
          samples := samples+1
  for (sl,sh,j0,j1,Z,m) in ([
      (-1,1,1,100,1/2,1/2),(1,0,1,100,1/2,1/2),
      (0,1,100,1,1/2,1/2),(0,1,1,16777215,1/2,1/2),
      (0,1,1,100,1,0),(0,1,1,100,1,1/2),
      (0,1,1,100,1/2,1/2)] : List (Rat × Rat × Nat × Nat × Rat × Rat)) do
    if checkCapCell sl sh j0 j1 Z m then
      throw (IO.userError "invalid margin accepted")
  let mut viewCells := 0
  let mut usefulDirectionCells := 0
  let mut smallestBound : Rat := 1000000
  let mut largestBound : Rat := 0
  for view in ([⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
      ⟨0x3f7eb77f,0,0x3dcccccd⟩] : List BitVec3) do
    match certifyStretchedView 0x3f800000 0x3f800000 view with
    | none => throw (IO.userError "view certificate missing")
    | some v =>
      for cell in List.range 16 do
        let j0 := cell*1048576
        let j1 := min ((cell+1)*1048576-1) 16777152
        match certifyCapCell (value v.z.lower) (value v.z.upper) j0 j1 with
        | none => pure ()
        | some c =>
          viewCells := viewCells+1
          let e := capCellDirectionErrorQ 0x3f800000 0x3f800000 c.radialMargin j1
          unless e>0 do throw (IO.userError "nonpositive direction bound")
          smallestBound := min smallestBound e
          largestBound := max largestBound e
          if e≤1/5000 then usefulDirectionCells := usefulDirectionCells+1
  unless accepted≥240 && rejected>0 && viewCells≥40 do
    throw (IO.userError "insufficient accepted/rejected cell coverage")
  IO.println s!"PASS: cap cells accepted={accepted}, rejected={rejected}, samples={samples}, invalid-rejected=7, certified-view cells={viewCells}"

  unless usefulDirectionCells>0 do throw (IO.userError "no useful rational direction bound")
  IO.println s!"rational direction bounds: {usefulDirectionCells}/{viewCells} below 1/5000; min={smallestBound}, max={largestBound}"

  let mut jointAccepted := 0
  for (j0,j1) in ([(1,1048575),(8388608,9437183)] : List (Nat × Nat)) do
    match certifyVndfDirectionCell 0x3f800000 0x3f800000 ⟨0x3f19999a,0,0x3f4ccccd⟩ j0 j1 with
    | none => throw (IO.userError "joint direction producer rejected interior band")
    | some c =>
      unless c.error>0 do throw (IO.userError "invalid joint error bound")
      jointAccepted := jointAccepted+1
  for (ax,view,j0,j1) in ([
      (0,⟨0,0,0x3f800000⟩,1,100),
      (0x40000000,⟨0,0,0x3f800000⟩,1,100),
      (0x3f800000,⟨0,0,0xbf800000⟩,1,100),
      (0x3f800000,⟨0,0,0x3f800000⟩,0,100),
      (0x3f800000,⟨0,0,0x3f800000⟩,1,16777215)] : List (Bits × BitVec3 × Nat × Nat)) do
    unless (certifyVndfDirectionCell ax 0x3f800000 view j0 j1).isNone do
      throw (IO.userError "invalid joint direction cell accepted")
  IO.println s!"joint direction producer: accepted={jointAccepted}, invalid-rejected=5"
