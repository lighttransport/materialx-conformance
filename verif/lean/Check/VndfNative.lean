import MtlxSpec.VndfDirectionPerturbation
open MtlxSpec.Certified MtlxSpec.Binary32

private def finiteVec (v : BitVec3) : Bool := exponent v.x<255 && exponent v.y<255 && exponent v.z<255
private def positive (x : Bits) : Bool := exponent x<255 && 0<value x
private def bits (v : BitVec3) : List Bits := [v.x,v.y,v.z]

private def emit (ax ay : Bits) (view : BitVec3) (azimuth height : Bits) (certified : Bool) : IO Unit := do
  let eligible := positive ax && value ax<=1 && positive ay && value ay<=1 && finiteVec view && positive view.z
  let mut valid := false
  let mut values : List Bits := List.replicate 18 0x7fc00000
  if eligible then
    let env := stretchedViewInput ax ay view
    let av := stretchedViewRawExpr.f32 env
    let ls := av.lengthF32
    let s := stretchedViewF32 ax ay view
    let u := pcgUniform24Bits azimuth
    let v := pcgUniform24Bits height
    let phase := capPhaseF32 u
    let z := capHeightF32 s.z v
    let q := (sub oneBits (mul z z).bits).bits
    let radial := capRadialF32 z
    let cap := capPointF32 s.z u v
    let sum : BitVec3 := ⟨(add cap.x s.x).bits,(add cap.y s.y).bits,(add cap.z s.z).bits⟩
    let raw := rawViewCapF32 ax ay s cap
    let lr := raw.lengthF32
    let half := verifiedVndfHalfF32 ax ay view u v
    valid := finiteVec av && positive ls && finiteVec s && finiteVec cap && exponent q<255 &&
      finiteVec sum && finiteVec raw && positive lr && finiteVec half && exponent phase<255 && exponent radial<255
    if valid then values := bits s++bits cap++bits raw++bits half++[u,v,phase,radial,ls,lr]
  let bulk := eligible && certified && height.toNat/256+64<=16777216
  let fields := [ax,ay]++bits view++[azimuth,height]
  IO.println ("V "++String.intercalate " " ((fields.map (fun x => toString x.toNat))++
    [if bulk then "1" else "0",if valid then "1" else "0"]++values.map (fun x => toString x.toNat)))

def main : IO Unit := do
  let axes : List (Bits × Bits) := [(0x3f800000,0x3f800000),(0x3e800000,0x3f400000),
    (0x38d1b717,0x38d1b717),(0x322bcc77,0x322bcc77)]
  let views : List BitVec3 := [⟨0,0,0x3f800000⟩,⟨0x3f19999a,0,0x3f4ccccd⟩,
    ⟨0x3eb851ec,0x3ef5c28f,0x3f4ccccd⟩,⟨0x3f7eb77f,0,0x3dcccccd⟩,
    ⟨0xbf19999a,0x80000000,0x3f4ccccd⟩]
  for (ax,ay) in axes do
    for view in views do
      let cert := (certifyStretchedView ax ay view).isSome
      for (a,h) in ([(0,0),(255,255),(256,256),(0x80000000,0x80000000),
        (0xffffff00,0xffffff00),(0xffffffff,0xffffffff),(0x80000000,0xffffbf00),
        (1,0xffffc000)] : List (Bits × Bits)) do emit ax ay view a h cert
  let mut seed : UInt32 := 0x51ed0f31
  for _ in List.range 64 do
    seed := 1664525*seed+1013904223
    let ax := UInt32.ofNat (0x38d1b717+seed.toNat%(0x3f800000-0x38d1b717+1))
    seed := 1664525*seed+1013904223
    let ay := UInt32.ofNat (0x38d1b717+seed.toNat%(0x3f800000-0x38d1b717+1))
    let view : BitVec3 := ⟨0x3f19999a,0,0x3f4ccccd⟩
    let cert := (certifyStretchedView ax ay view).isSome
    seed := 1664525*seed+1013904223
    let a := seed
    seed := 1664525*seed+1013904223
    emit ax ay view a seed cert
  for ax in ([0,0x80000000,0xbf800000,0x3f800001,0x7f800000,0x7fc00000] : List Bits) do
    emit ax 0x3f800000 ⟨0,0,0x3f800000⟩ 0 0 false
  for view in ([⟨0,0,0⟩,⟨0,0,0x80000000⟩,⟨0,0,0xbf800000⟩,
      ⟨0x7fc00000,0,0x3f800000⟩,⟨0,0x7f800000,0x3f800000⟩,
      ⟨0x7f7fffff,0x7f7fffff,0x7f7fffff⟩,⟨0,0,1⟩] : List BitVec3) do
    emit 0x3f800000 0x3f800000 view 0 0 false
