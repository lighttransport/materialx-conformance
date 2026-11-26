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

Configure exit 0; `ctest -N` registered **178 tests**. Run result:

```text
98% tests passed, 4 tests failed out of 178
Total Test time (real) = 1737.70 sec
```

Skipped: `albedo_certifier_smoke`, `gpu_furnace_energy`, `verified_math_cli`.

Passing evidence includes `osl_patches_applied`,
`dump_diff_libraries`, `dump_diff_fixtures`, `dump_diff_corpus`, `lean_axioms`,
`albedo_certificate_replay`, `normal_albedo_certificate`,
`geometry_albedo_certificate`, `upgrade_diff_legacy`, `transmission_native`, and
the hair extension tag/provenance gates.

## Four failures (all reproduced; causes recorded, not silently dismissed)

| Test | Cause |
|---|---|
| `osl_image_comparison` | `FileNotFoundError: /mnt/nvme02/work/lightrt/examples/mtlxrender/mtlxrender` (native renderer binary absent) |
| `lightrt_viewdirection` | `make -C /mnt/nvme02/work/lightrt/examples/mtlxrender` fails: `main.c:29:10: fatal error: exr.h: No such file or directory` |
| `lightrt_conductor_anisotropic` | same `exr.h` build failure |
| `albedo_lookup_lean_native` | Lean/native table mismatch at `(1023410175, 1056964608, 1069547520)`: native `1.0340273117250363` vs Lean `2329626956837645/2251799813685248 ≈ 1.034416...`; reproducible on a second run. Neither `tests/albedo_lookup_native.py` nor the albedo lookup modules nor lightrt changed in this goal's commits (last relevant changes `0a4bb20`, `c8595f4`), so this is a pre-existing discrepancy on this host, recorded as an open verification item. |

The first three are external toolchain prerequisites, not proof regressions.
The fourth is a genuine numeric finding and is not claimed as resolved.
