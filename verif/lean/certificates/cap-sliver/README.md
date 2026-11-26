# Cap-sliver partition certificates

Opt-in kernel-replay data for the EXT-001 α = 0.15, μ = 1/16 grazing-sliver mass
bound. Nothing here is imported by the `MtlxSpec` umbrella; the dedicated ctests
`cap_sliver_kernel` and `cap_sliver_axioms` build and audit it.

## Artifacts

| Path | Role |
|---|---|
| `tree-depth24.txt` | The partition tree (prefix order, `S u|v q` splits, `G`/`R` leaves), depth cap 24, produced by `MtlxSpec/Check/CapSliverSecondTree.lean`. |
| `../../MtlxSpec/Extension/CapSliverCertData/` | 796 generated chunks, one `checkUvPartition capSecondJetLeaf ... = some ...` per leaf, each closed by `decide +kernel`. |
| `../../MtlxSpec/Extension/CapSliverCertData.lean` | Generated aggregator: split composition lemmas per interior node, plus `capSliver_mass_le`. |
| `../../MtlxSpec/Extension/CapSliverMassKernel.lean` | Hand-written join: `sampling_energy_alpha015_capSliver_verified` discharges the mass premise, and `sampling_energy_alpha015_capSliver_factored` also discharges the good-set premise from the Fresnel/mask factor contracts. |

## Reproduce

```sh
cd verif/lean
lake exe mtlxspec-cap-sliver-second-tree 24 > certificates/cap-sliver/tree-depth24.txt   # ~4.5 min
cd ../..
python3 scripts/lobe-error/gen_cap_sliver_cert.py \
  verif/lean/certificates/cap-sliver/tree-depth24.txt \
  --out verif/lean --chunk-leaves 1 \
  --leaf capSecondJetLeaf \
  --module MtlxSpec.Extension.SliverIncidenceSecond \
  --mass-theorem capSecond_mass_of_partition \
  --bound capSliverBound
lake build MtlxSpec.Extension.CapSliverMassKernel   # ~40 min on 32 cores
```

The generator is untrusted: every emitted equation is checked by the Lean kernel.
Re-running the tree generator with a different split heuristic yields a different
(equally valid) partition; only the committed tree defines this certificate.

## Measured shape

- 796 leaves, 0 unresolved, 1 reserved strip; distinct cell counts: 271 u-intervals × 59 v-intervals.
- Upper integral exactly `capSliverBound = 27881965625/70368744177664 ≈ 3.96227e-4`.
- Budget slack: `1101/1000000 + (1 + 2^-24)·capSliverBound ≈ 1.4974e-3 ≤ 3/2000`, margin ≈ 2.7e-6.
- Kernel cost measured on this machine: **121 s and 13.9 GB peak RSS per leaf**
  (a single `lean` process elaborating one chunk). Total ≈ 26 CPU-hours.
- Parallelism is bounded by memory, not cores: at ~14 GB per process only ~7
  workers fit in 125 GB. Lake has no job option in this version;
  `LEAN_NUM_THREADS=7` bounds its task pool.
- **Completed replay (2026-11-26):** `lake build MtlxSpec.Extension.CapSliverCertData`
  exited **0** in **11,285 s (3 h 8 min)** over **10,106 jobs**, with all 796 chunk
  equations and the aggregate `capSliver_mass_le` kernel-checked. The build was
  resumed once after a full disk was relieved by relocating rebuildable binaries;
  completed chunks were retained.
- Because a replay is expensive, `cap_sliver_kernel` is registered with a 6-hour
  timeout and is built incrementally — restarting resumes instead of repeating
  finished chunks. It now passes in 7.34 s from a warm tree.
- `cap_sliver_tree_repro` re-runs the untrusted tree generator (279.84 s) and
  checks byte identity with the committed tree; `cap_sliver_certificate_audit`
  then checks tree ↔ chunks ↔ aggregate consistency and response bounds in 0.21 s.
- `cap_sliver_axioms` passes in 9.77 s; `lean_axioms` passes in 102.77 s with
  **58,541 theorems in 1,246 modules** and only `[propext, Classical.choice, Quot.sound]`.
