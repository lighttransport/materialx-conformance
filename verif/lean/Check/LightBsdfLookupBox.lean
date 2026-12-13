import MtlxSpec.Extension.LightBsdfRoundedWeight

open MtlxSpec.LightBsdf MtlxSpec.Certified MtlxSpec.AlbedoTableLookup

private def insideCell : LookupAxis := ⟨65/128, 1/1024, by norm_num⟩
private def acrossEdge : LookupAxis := ⟨1/2, 1/1024, by norm_num⟩
private def glass : LookupBox := ⟨insideCell, insideCell, ⟨3/2, 1/10000, by norm_num⟩, 1⟩

def main : IO Unit := do
  let crossed := { glass with mu := acrossEdge, alpha := acrossEdge }
  let atEdge : LookupAxis := ⟨1/2, 0, le_rfl⟩
  let unsupported := { glass with mu := ⟨1/1024, 1/512, by norm_num⟩ }
  let slabExit := { glass with eta := ⟨3/2, 1/50, by norm_num⟩ }
  let matched := { glass with eta := ⟨1, 0, le_rfl⟩ }
  let missing := { glass with alpha := ⟨1/128, 0, le_rfl⟩ }
  let prepared := preparedBox (23/32) (3/2) true (1/2) 0 (3/4) 1
  let bound := enclosedAlbedoUpper32 (alphaAxis (23/32)) (specularF0Axis 1 (3/2))
    (viewAxis (1/2) 0 (3/4))
  let q : ParamsQ := ⟨1, fun _ => 1/2, 1/4, 1, 23/32, 3/2, 1/4, 1/4, fun _ => 1/2, 1/4,
    fun _ => 1/2, 1/2, 3/2, fun _ => 1, false⟩
  let c := roundedLayers q (1/8) bound (1/4) 0
  let exact : List ℚ := [c.spec, c.diffuse, c.sss, c.glass, c.glassComp, c.metal, c.metalComp]
  -- exact values at these inputs, from the same formulas without rounding
  let T : ℚ := (1 - 1/4 * (1/2)) * (1 - 1/4 * (1/8))
  let spec := T * (3/4) * (3/4)
  let glassValue := T * (3/4) * (1/4)
  let want : List ℚ := [spec, spec * (1 - bound) * (3/4), spec * (1 - bound) * (1/4), glassValue,
    glassValue * (3/4), T * (1/4), T * (1/4) * (3/4)]
  let alphaWords := wordAxis (alphaAxis (23/32)) (1/64)
  let f0Words := wordAxis (specularF0Axis 1 (3/2)) 0
  let viewWords := wordAxis (viewAxis (1/2) 0 (3/4)) 0
  let wordBound := wordAlbedoUpper32 alphaWords f0Words viewWords
  let weight := weightDown32 (1/4) (1/25) (7/8) (1/2) 0 (13/16) (-1/4) (1/4) (7/8)
  let checks : List (String × Bool) := [
    ("rounded weight", 0 < weight && weight < 1),
    ("word endpoints", bound ≤ wordBound && wordBound - bound < 1/100000),
    ("lobe albedos", diffuseAlbedo32 (4/5) (1/2) ≤ 2/5 && 2/5 - diffuseAlbedo32 (4/5) (1/2) < 1/1000000
        && compAlbedo32 (1/4) (1/2) == 5/8),
    ("rounded layers", (exact.zip want).all fun (a, b) => a ≤ b && b - a < 1/100000),
    ("enclosed reflection bound", 0 < bound && bound < 1),
    ("prepared inputs", prepared.supported && prepared.gain > 1),
    ("single cell", insideCell.cells == [32] && glass.upper == installedEntryQ 1 32 32 &&
        glass.gain > 1),
    ("four cells", acrossEdge.cells == [31, 32] &&
        crossed.upper == rectangleMax installedEntryQ 1 31 32 31 32 && crossed.gain > 1),
    ("boundary", atEdge.cells == [31, 32]),
    ("unsupported", unsupported.gain == 1),
    ("IOR slab exit", slabExit.gain == 1),
    ("index match", matched.gain == 1),
    ("uncertified", missing.supported && missing.upper == 1 && missing.gain == 1)]
  for (name, ok) in checks do
    unless ok do throw (IO.userError s!"lookup failure: {name}")
  IO.println s!"{checks.length} lookup cases passed"

-- At one absorption depth, specialize the proved energy identity to white
-- and fully absorbing transmission. Reflection survives in both cases.
open Real MtlxSpec MtlxSpec.Transport

example (b : LookupBox) (cert : UsefulInstalledAlbedoCertificates)
    (θ a e d : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) (ha : 0 < a) (he : 0 ≤ e)
    (hd : 0 < d) (h : b.Covers (cos θ) a e) :
    let safe := b.gain_safe cert _ _ _ h (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ht1⟩) ha he
    let energy := fun c =>
      (compensatedGlass θ a e ha he ht ht1 c d d b.gain safe.1 safe.2).energy
    energy 1 = b.gain * visibleNormalAlbedo (cos θ) a e ∧
    energy 0 = b.gain * thinAlbedo (splitWall (cos θ) a e 0 he) (cos θ) a := by
  dsimp only
  constructor
  · simpa [clamp01] using b.energy_at_depth cert θ a e d 1 ht ht1 ha he hd h
  · simpa [clamp01] using b.energy_at_depth cert θ a e d 0 ht ht1 ha he hd h
