# materialx-conformance

A Lean 4 model of [MaterialX](https://materialx.org) 1.39 — the document format, node
definitions and node graphs, the standard node operations and the OpenPBR shading model — plus
differential conformance tests that replay Lean-generated vectors and compare whole documents
across three implementations:

- the **Lean model** (`verif/lean`),
- **LightUSD** (document resolution) and **LightRT** (node evaluation, BSDFs, rendering),
- the **reference MaterialX library** (official PyPI wheel).

Findings — places where the specification text, the reference implementation and LightUSD/LightRT
disagree — are kept in a citation-checked registry (`verif/lean/ISSUES.md`).

[![GitHub Sponsors](https://img.shields.io/badge/Sponsor-%E2%9D%A4-pink?logo=github)](https://github.com/sponsors/lighttransport)

**Website: <https://materialx-conformance.lighttransport.workers.dev/>**: status, the Lean
formalization, spec findings, and an interactive [kernel error viewer](https://materialx-conformance.lighttransport.workers.dev/viewer/).

Current state: [doc/STATUS.md](doc/STATUS.md).

## Layout

| Path | Contents |
| --- | --- |
| `materialx/1.39/` | Verbatim copies of the specification documents and data libraries the model cites, with provenance and hashes |
| `materialx/lighttransport/1.0/` | Authored (not upstream) certified-BSDF extension library, with `authored-extension` provenance. Request draft: `issues/spec-extension/EXT-001-*.md`; registry: `verif/lean/EXTENSIONS.md` |
| `verif/lean/` | The Lean project: `MtlxSpec/` (model and proofs), `Gen/` (vector generators), `Check/` (corpus checker), `Test/`, `Audit/` |
| `tests/generated/lean/` | Canonical generated vectors (`.inc` X-macro tables) |
| `tests/` | Differential drivers (`run-dump-diff.py`, `oracle_dump.py`) and fixtures |
| `scripts/` | Gates: issue tags, spec citations, native vector copy; oracle setup |
| `doc/` | Status and dated validation reports |
| `issues/` | Draft upstream issue reports |
| `web/site/`, `web/viewer/` | Report site builder and WASM kernel viewer (Cloudflare; `npm run build` → `dist/`) |

## Quick start

```sh
cd verif/lean && lake exe cache get && lake build mtlxspec-albedo-rational-certificate
python3 ../../scripts/regenerate-albedo-certificates.py   # untracked certificate proofs from seeds (~45 min)
lake build && cd ../..
cmake -S . -B build
ctest --test-dir build -L lean                      # build, runtime tests, axiom audit, vector drift
ctest --test-dir build -R 'spec_citations|issue_tags|spec_provenance'

# Differential tests need the implementations:
scripts/setup-oracle.sh                             # reference MaterialX wheel under build/
cmake -S . -B build \
  -DLIGHTUSD_ROOT=<LightUSD checkout> -DLIGHTUSD_BUILD_DIR=<LightUSD build dir> \
  -DLIGHTRT_ROOT=<LightRT checkout> -DMATERIALX_ROOT=<MaterialX checkout> \
  -DORACLE_PYTHON=python3 -DORACLE_PYTHONPATH=$PWD/build/materialx-oracle/site-packages
ctest --test-dir build --output-on-failure

# With the full paths configured, build and run all native and conformance gates.
# Output, including skips or failures, is recorded under build/verification.log.
scripts/verify-local.sh
```

Some implementation-dependent tests are registered only when their paths are configured;
others report a skip when a dependency is missing. `-DMTLXSPEC_REQUIRE_FULL_SUITE=ON`
rejects missing required paths, and `scripts/verify-local.sh` rejects conformance-test skips.
The LightUSD selection can still report platform-dependent skips; review them in the log.

The finite trigonometric replay uses MPFR/GMP development headers and libraries
(test-only; product rendering still uses the C standard library). Passive-film
validation uses `mpmath` in `MPMATH_PYTHON`, independently configurable from the
reference MaterialX Python. For example, select an interpreter containing both
`numpy` and `mpmath` with `-DNUMPY_PYTHON=python3 -DMPMATH_PYTHON=python3`.
Full-suite mode requires the film oracle; missing it fails instead of skipping.

An optional independent image gate uses a separately built MaterialXView and the
configured MaterialX checkout, together with LightUSD's CPU path tracer:

```sh
cmake -S . -B build -DMATERIALX_VIEW=/path/to/MaterialXView
<LightUSD checkout>/scripts/xctest.sh ctest --test-dir build -R '^materialxview_image_comparison$' --output-on-failure
```

For example, build the reference viewer from a MaterialX source checkout with:

```sh
cmake -S <MaterialX checkout> -B /tmp/materialxview-build -G Ninja \
  -DCMAKE_BUILD_TYPE=Release -DMATERIALX_BUILD_VIEWER=ON \
  -DMATERIALX_BUILD_RENDER=ON -DMATERIALX_BUILD_PYTHON=OFF
CMAKE_POLICY_VERSION_MINIMUM=3.5 cmake --build /tmp/materialxview-build --target MaterialXView
```

The compatibility setting permits NanoGUI's resource-generation script to run
on newer CMake versions. The comparison requires Xvfb and uses only Python's
standard library. See
[the comparison report](doc/validation/materialxview-comparison.md) for scene
matching, thresholds, the current coverage, and its limitations.

## Relationship to LightUSD and LightRT

The Lean generators are the source of truth for `tests/generated/lean/*.inc`. LightUSD compiles a
copy (`tests/core/generated/lean-mtlx/`, replayed by `tests/core/test_mtlx_lean_vectors.cc`);
`scripts/check-native-vector-copy.py` checks the copy is byte-identical.

## License

Original code, proofs and text: Apache-2.0 (`LICENSE`). Vendored MaterialX files keep their own
license; see `THIRD_PARTY_NOTICES.md`. An independent project by Light Transport Entertainment
Inc., not affiliated with or endorsed by the MaterialX project or the Academy Software Foundation.

For an optional CPU path-tracer comparison against generated MaterialX OSL,
use `python3 scripts/osl_image_compare.py --help` after building the MaterialX
OSL driver, `oslc`, and `testrender`. The driver runs four example materials in
a constant white environment by default (or `--environment` for HDR) and reports
exposure-fitted masked image errors. It requires LightRT with `--pixel-filter tent`
support and matches the OSL reference pixel filter by default. Build the optional
`scripts/read_exr_float.cc` helper and pass `--exr-reader` for finite-checked linear
EXR errors; `--probe-transmission-ior` adds controlled weighted-IOR glass cases. It is
a diagnostic, not a parity gate. See [the OSL validation note](doc/validation/osl-validation.md)
for the reference versions, results, and limitations.

OSL `testrender` comparison: see `doc/validation/osl-comparison.md` (`scripts/setup-osl.sh`, opt-in `osl_image_comparison`).
