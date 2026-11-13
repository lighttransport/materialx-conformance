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

Current state: [doc/STATUS.md](doc/STATUS.md).

## Layout

| Path | Contents |
| --- | --- |
| `materialx/1.39/` | Verbatim copies of the specification documents and data libraries the model cites, with provenance and hashes |
| `verif/lean/` | The Lean project: `MtlxSpec/` (model and proofs), `Gen/` (vector generators), `Check/` (corpus checker), `Test/`, `Audit/` |
| `tests/generated/lean/` | Canonical generated vectors (`.inc` X-macro tables) |
| `tests/` | Differential drivers (`run-dump-diff.py`, `oracle_dump.py`) and fixtures |
| `scripts/` | Gates: issue tags, spec citations, native vector copy; oracle setup |
| `doc/` | Status and dated validation reports |
| `issues/` | Draft upstream issue reports |
| `pages/` | Static report site builder |

## Quick start

```sh
cd verif/lean && lake exe cache get && lake build && cd ../..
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

## Relationship to LightUSD and LightRT

The Lean generators are the source of truth for `tests/generated/lean/*.inc`. LightUSD compiles a
copy (`tests/core/generated/lean-mtlx/`, replayed by `tests/core/test_mtlx_lean_vectors.cc`);
`scripts/check-native-vector-copy.py` checks the copy is byte-identical.

## License

Original code, proofs and text: Apache-2.0 (`LICENSE`). Vendored MaterialX files keep their own
license; see `THIRD_PARTY_NOTICES.md`. An independent project by Light Transport Entertainment
Inc., not affiliated with or endorsed by the MaterialX project or the Academy Software Foundation.
