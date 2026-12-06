# Uniform albedo replay fixture

`eta1-alpha32-mu32.uvp` is a balanced 64-by-64 UV partition (4096 leaves).
It contains topology only. The reader recomputes all physical ranges; there
are no supplied numerical leaf bounds to trust.

The parameter box covers the full installed mu/alpha cell `[32/64,33/64]²`
and outward-encloses the installed binary64 eta slab centred at 1.5 with its
stored 0.01 halfwidth. Its six binary32 endpoint encodings are:

```
1056964608 1057226752 1056964608 1057226752 1069463633 1069631407
```

The compiled proved checker returns ideal cap-integral upper
`45125912753286330689114376960517736646737657859 / 45671926166590716193865151022383844364247891968`
(about 0.988044879), below the installed entry `16665765/16777216`
(about 0.993357003). Replay took 133 seconds on the review machine.

```sh
python3 tests/albedo_uniform_installed_cell.py \
  --lean-checker verif/lean/.lake/build/bin/mtlxspec-albedo-uniform-integral \
  --header /path/to/lightrt/examples/mtlxrender/cert_albedo_table.h
```

This older replay remains executable acceptance. The separate root-imported
`MtlxSpec/AlbedoCertificates/Cell1_32_32.lean` kernel-checks a pruned rational
certificate and proves `InstalledVisibleAlbedoCellBound 1 32 32`, including
physical VNDF measure transport and exact installed parameter-domain binding.
Its 28 zero-response leaves certify `1017/1024`, below the unchanged entry.
Six useful installed cells now have root-imported proofs; the complete table oracle is open.

`eta1-alpha32-mu32.uvs` preserves only this candidate search pattern. `UVS1`
uses the same rational U/V splits as UVP1, with `L` requesting a fresh witness
and `A` requesting the analytic unit fallback. It contains no trusted response
bounds. The generator recomputes L witnesses for the requested material box,
checks all splits and the final integral, and emits Lean data whose numerical
acceptance still requires a kernel proof. On the review machine, replaying
this seed takes about one second and reproduces the checked source exactly.

```sh
cd verif/lean
lake build mtlxspec-albedo-rational-certificate
.lake/build/bin/mtlxspec-albedo-rational-certificate \
  certificates/albedo/eta1-alpha32-mu32.uvs /tmp/Cell.lean 1 32 32
lake env lean /tmp/Cell.lean
```

Instead of a topology path, `adaptive:12` searches with twelve alternating
binary splits. This is an untrusted candidate search; it does not bypass the
exact checker or kernel acceptance. Full native finite arithmetic and outgoing
solid-angle transport remain outside this ideal VNDF certificate.

The same middle-cell seed also reproduces mu indices 31,33,34. The loss-form
seeds `eta1-alpha63-mu63.uvs` (235 leaves) and `eta1-alpha62-mu63.uvs`
(158 leaves) reproduce the two high-roughness certificates using `--isotropic`;
the latter additionally uses `--cached` for separate per-leaf kernel checks.
The replay CTest compares all six generated Lean sources and seeds byte-for-byte.
No stored upper endpoint is changed.
