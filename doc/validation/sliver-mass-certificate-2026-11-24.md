# Cap-input sliver mass certificate — status (2026-11-24)

Context: replacing the `herr` hypothesis with a proved uniform bound. The absolute bad-set
energy theorem (`SamplingSplitAbs`) and the parameterised sliver classifier/mass theorem
(`SamplingSliverSet.sliver_mass_capInput_le`) are in the Lean umbrella. This note records
what the UV-partition route can and cannot certify.

## Tool

`Check/SliverPartition.lean` (exe `mtlxspec-sliver-partition`) builds an adaptive UV tree
from `sliverOhLeaf t ax ay view`, then calls `checkUvPartition` and prints the upper bound
of the sliver mass. Rebuild/run from `verif/lean`:

```sh
lake build mtlxspec-sliver-partition
.lake/build/bin/mtlxspec-sliver-partition
```

## Evidence

Moderate view (`view = (0.6, 0, 0.8)`, `ax = 0.25`, `ay = 0.75`, cutoff `t = 1/10`):

```
t=1/10 depth=4 upper=5/64    (= 0.078125)
t=1/10 depth=5 upper=5/128   (= 0.0390625)
t=1/10 depth=6 upper=11/512  (= 0.021484375)
```

The certificate halves with each refinement level and is well below the 7e-4 reserve after
a few more levels — the machinery is sound and usable when the incidence enclosure is tight.

Grazing herr cell (`alpha = 0.15`, `view = (sqrt(1-1/256), 0, 1/16)` encoded as
`0x3f7f7fe0, 0, 0x3d800000`, cutoff `t = 1/10000`):

```
depth=4 upper=1/1
depth=5 upper=1/1
depth=6 upper=1/1
depth=7,8,9: did not finish within 900 s (compiled exe)
```

At 4096 leaves the incidence enclosure is still too wide to classify any rectangle, so the
partition route does not deliver the small sliver mass at this cell at feasible cost. This
matches the earlier O(1/N) enclosure observation in
`binary32-lobe-error-2026-11-20.md`.

## Consequence

The analytic cap-mass bound is required for the grazing cell. The numerical pre-check
`scripts/lobe-error/check_cap_mass.py` shows the target is easy to meet if the mass can be
bounded analytically (rho = 1e-4 gives ~2.5e-5 mass for the exiting case and zero for the
entering case, total bound ~3.6e-5 vs the 7e-4 reserve). The UV-partition certificate remains
available for non-grazing cells and as a cross-check.
