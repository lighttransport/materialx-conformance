# Maximal conformance subset — 2026-11-26 (NOT a full-suite pass)

This record is deliberately labelled: the **full configured suite did not run**.
`MTLXSPEC_REQUIRE_FULL_SUITE=ON` cannot be configured on this host, so the
results below are the maximal feasible subset with MaterialX 1.39.5 and OSL
oracles enabled.

## Why the full suite is blocked

- No `MaterialXView` executable exists under `/mnt/nvme01`, `/mnt/nvme02` or
  `/home/syoyo` (the search found only documentation images named
  `MaterialXView_*.png`).
- `CMakeLists.txt:38-52` requires `LIGHTUSD_ROOT/src/core/mtlx-resolve.cc` when
  `MTLXSPEC_REQUIRE_FULL_SUITE=ON`. That file is absent after LightUSD's C11
  rewrite; `/mnt/nvme02/work/tinyusdz-repo/main/src/core` contains only
  `mtlx-file.cc`. This is the same blocker recorded in `doc/STATUS.md:229`.

Neither blocker is in this repository's scope, and no missing file was faked.

## Oracle provenance actually used

```sh
bash scripts/setup-oracle.sh
# exit 0: -DORACLE_PYTHON=python3
#         -DORACLE_PYTHONPATH=/mnt/nvme02/work/materialx-conformance/build/materialx-oracle/site-packages
PYTHONPATH=build/materialx-oracle/site-packages python3 -c \
  'import MaterialX; print(MaterialX.getVersionString())'
# 1.39.5
```

- `MATERIALX_ROOT=/mnt/nvme02/work/MaterialX`
- `LIGHTRT_ROOT=/mnt/nvme02/work/lightrt`
- `LIGHTUSD_ROOT=/mnt/nvme02/work/tinyusdz-repo/main`
- `LIGHTUSD_BUILD_DIR=/mnt/nvme02/work/tinyusdz-repo/main/build_ninja`
- `OSL_INSTALL=/mnt/nvme01/tmp/mtlx-osl-verif/install`
  (`bin/{oslc,testrender,mtlx_osl_render}`, `share/OSL/shaders/stdosl.h` all present)
- `MTLXSPEC_REQUIRE_FULL_SUITE=OFF` (see blockers above)

## Command and result

```sh
cmake -S . -B /tmp/opencode/full-subset-build -G Ninja \
  -DMTLXSPEC_REQUIRE_FULL_SUITE=OFF \
  -DLIGHTUSD_ROOT=/mnt/nvme02/work/tinyusdz-repo/main \
  -DLIGHTUSD_BUILD_DIR=/mnt/nvme02/work/tinyusdz-repo/main/build_ninja \
  -DMATERIALX_ROOT=/mnt/nvme02/work/MaterialX \
  -DLIGHTRT_ROOT=/mnt/nvme02/work/lightrt \
  -DOSL_INSTALL=/mnt/nvme01/tmp/mtlx-osl-verif/install \
  -DORACLE_PYTHON=python3 \
  -DORACLE_PYTHONPATH=/mnt/nvme02/work/materialx-conformance/build/materialx-oracle/site-packages
ctest --test-dir /tmp/opencode/full-subset-build -j8 --output-on-failure
```

Configure exit 0; `ctest -N` registered **178 tests**. First run: 174 pass /
3 skip / 4 fail. After restoring the missing local lightrt dependency layout
(symlink `examples/mtlxrender/deps` → `lightrt-mtlx/examples/mtlxrender/deps`,
which supplies `tinyexr` and `tiny_gltf_v3.h`, then `make -j8 mtlxrender`), a
second full subset run gave:

```text
99% tests passed, 2 tests failed out of 178
Total Test time (real) = 1774.68 sec
```

Only `albedo_certifier_smoke` was skipped in the rerun. `osl_image_comparison`,
`lightrt_viewdirection` and `lightrt_conductor_anisotropic` now **pass**;
`gpu_furnace_energy` starts running once `mtlxrender` exists and fails only on
its CPU path (all 13 `rt` and `hip` cases print `PASS`, every `cpu` case prints
`render failed`). This is an environment limitation, not a proof regression.

Passing evidence includes `osl_patches_applied`,
`dump_diff_libraries`, `dump_diff_fixtures`, `dump_diff_corpus`, `lean_axioms`,
`albedo_certificate_replay`, `normal_albedo_certificate`,
`geometry_albedo_certificate`, `upgrade_diff_legacy`, `transmission_native`, and
the hair extension tag/provenance gates.

## Remaining failures (rerun; causes recorded, not silently dismissed)

| Test | Cause |
|---|---|
| `albedo_lookup_lean_native` | Lean/native table mismatch at `(1023410175, 1056964608, 1069547520)` = `(mu≈1/32, alpha=1/2, eta=3/2)`: native `1.0340273117250363` vs Lean `2329626956837645/2251799813685248 ≈ 1.0345622` (difference ≈ 5.35e-4), reproducible across runs. Neither `tests/albedo_lookup_native.py` nor the albedo lookup modules nor lightrt changed in this goal's commits (last relevant changes `0a4bb20`, `c8595f4`), so this is a pre-existing discrepancy, recorded as an open verification item. |
| `gpu_furnace_energy` | All 13 `rt` and `hip` furnace cases print `PASS`; all 13 `cpu` cases print `render failed` with the scene loaded (`obj: 9216 triangles`, `bind: ... open_pbr_surface`). The CPU back-end of the locally built `mtlxrender` cannot render in this environment; no value comparison is reported for it. |

First-run failures fixed by the local lightrt dependency layout:
`osl_image_comparison` (missing `mtlxrender`), `lightrt_viewdirection` and
`lightrt_conductor_anisotropic` (`exr.h`). No source in this repository or in
lightrt was modified for that fix; the symlink is an untracked local build
environment change.
