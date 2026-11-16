import MtlxSpec.FiniteBranchEvent
open MtlxSpec.Certified MtlxSpec.Binary32

private def kernelRow (r t : Bits) : IO Unit := do
  let (valid,k,wr,wt) := match finiteBranchKernel r t with
    | none => (0,0,0,0)
    | some out => (1,out.threshold,out.reflectionWeight,out.transmissionWeight)
  IO.println s!"K {r.toNat} {t.toNat} {valid} {k} {wr.toNat} {wt.toNat}"

private def physicalRow (factor alpha eta azimuth radial branch : Bits) : IO Unit := do
  let cosine := ndf24HalfCosF32 alpha azimuth radial
  let (valid,k,wr,wt,weight,reflected) := match allocatedCosKernel factor alpha eta cosine with
    | none => (0,0,0,0,quietNaN,0)
    | some kernel => (1,kernel.threshold,kernel.reflectionWeight,kernel.transmissionWeight,
        branchEventF32 kernel branch,if branch.toNat/256<kernel.threshold then 1 else 0)
  let budget := scaleUnitF32 factor (sampledCosPowerF32 alpha eta cosine)
  IO.println s!"E {factor.toNat} {alpha.toNat} {eta.toNat} {azimuth.toNat} {radial.toNat} {branch.toNat} {valid} {k} {wr.toNat} {wt.toNat} {weight.toNat} {reflected} {budget.toNat}"

def main : IO Unit := do
  for r in ([0,1,2,0x007fffff,0x00800000,0x33800000,0x3dcccccd,0x3f000000,0x3f800000,0x40000000,0x7f7fffff,0x7f800000,0x80000000,0xbf000000] : List Bits) do
    for t in ([0,1,2,0x00800000,0x3dcccccd,0x3f000000,0x3f800000,0x40000000,0x7f7fffff,0x7fc00000] : List Bits) do kernelRow r t
  let mut seed : Bits := 0xb2a6c4e5
  for _ in List.range 512 do
    seed := 1664525*seed+1013904223
    let r := UInt32.ofNat (seed.toNat%0x40800000)
    seed := 1664525*seed+1013904223
    let t := UInt32.ofNat (seed.toNat%0x40800000)
    kernelRow r t
  for alpha in ([1,0x00800000,0x33800000,0x3a800000,0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for eta in ([0x3f000000,0x3f800000,0x3fc00000,0x40000000] : List Bits) do
      for radial in ([0,0x3fffffff,0x7fffffff,0xbfffffff,0xffffffff] : List Bits) do
        physicalRow 0x3f800000 alpha eta 0x89abcdef radial 0x76543210
  for _ in List.range 256 do
    seed := 1664525*seed+1013904223
    let alpha := UInt32.ofNat (0x3a800000+seed.toNat%(0x3f800000-0x3a800000+1))
    seed := 1664525*seed+1013904223
    let azimuth := seed
    seed := 1664525*seed+1013904223
    let radial := seed
    seed := 1664525*seed+1013904223
    physicalRow 0x3f9b0000 alpha 0x3f000000 azimuth radial seed
