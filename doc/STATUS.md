# Status

Snapshot: 2026-11-11. Phase 1 (document format, parsing, node definitions and graph structure)
is complete. Phases 2-4 (node operations and OpenPBR, validation rendering without textures,
textures and procedurals) have not started; nothing below makes a claim about them.

**Suite: 12 of 12 ctest tests pass with every external implementation required
(`-DMTLXSPEC_REQUIRE_FULL_SUITE=ON`), no skips.**

## 1. Test suite

| Test | What it checks | Result |
| --- | --- | --- |
| `lean_build` | The model and every proof compile | pass |
| `lean_test` | Runtime checks of the computable definitions | pass |
| `lean_vectors_check` | Generated vectors match the committed files | pass, 3 files, no drift |
| `lean_axioms` | No `sorry`, project axiom or `native_decide` in any theorem | pass; only `propext`, `Classical.choice`, `Quot.sound` |
| `spec_citations` | Quoted specification text is at the cited lines | pass, 11 rows, 30 quote fragments |
| `issue_tags` | Registry rows and `SPEC-ISSUE` tags are in bijection | pass, 11 tags |
| `spec_provenance` | Vendored specification files match their hashes | pass |
| `native_vector_copy` | LightUSD compiles the canonical vector bytes | pass |
| `native_lean_vectors` | LightUSD replays the vectors | pass, 183 checks |
| `dump_diff_libraries` | Three-way dump comparison, vendored libraries | pass, 11 files |
| `dump_diff_fixtures` | Three-way dump comparison, include/namespace/token fixtures | pass, 4 files |
| `dump_diff_corpus` | Three-way dump comparison, MaterialX libraries, TestSuite and Examples | pass, 252 files |

Two negative controls were run by hand and are not part of the suite: a tampered LightUSD dump
makes `run-dump-diff.py` fail, and a planted `sorry` makes the axiom audit fail.

## 2. Document conformance (Phase 1)

The canonical resolved-document dump records, for every node definition, node graph and node,
the resolved definition and every input's binding with file prefixes, interface tokens and color
spaces applied. It is produced independently by the Lean model, by LightUSD (`lmtlxinfo`) and by
the reference MaterialX library (wheel 1.39.5) and compared byte for byte.

| Corpus | Files | LightUSD = model | reference = model |
| --- | --- | --- | --- |
| MaterialX `libraries/` + `resources/Materials/` (commit `9176de82`) | 252 | 252 | 252 |
| `tests/fixtures/` | 4 | 4 | 4 |

The allowlist of tolerated reference differences is empty.

Reaching agreement required four corrections to the first version of the model, each found by
the reference comparison: a nodedef's output type may be inherited; a nodedef without outputs is
typed `color3` by the reference; node categories and nodedef names are qualified by the namespace
in scope; and `Node.getNodeDef` does not fall back to a rough match by default. Interface-token
substitution was added to the model for the same reason.

What the dump does **not** cover: version upgrade of pre-1.39 documents (the comparison reads
them without upgrading), units, geometry assignment (`look`, `materialassign`, `collection`),
`typedef` struct values, and `implementation` elements.

## 3. What the Lean model covers

1,513 lines in 7 modules, 42 stated theorems. See `verif/lean/README.md` for the list of
results and for what is not proven. The main open proof obligation is that inlining a
graph-defined node preserves the denotation of the enclosing graph.

## 4. Findings registry

11 entries (`verif/lean/ISSUES.md`): 10 reproduced against the reference library
(`confirmed`), 1 `note`. Seven are places where the reference contradicts the specification text
(name validity, value separators, stringarray escapes, duplicate sibling names, interface-token
scope, version comparison, nodedefs without outputs); four are places where the text does not
determine the behaviour (numeric literal syntax, default array length, XInclude placement and
precedence, signature ambiguity).

Evidence from the shipped data library: under the strict reading, 9 node instances in
`stdlib_ng.mtlx` match more than one signature (LEAN-101); all 2,036 typed values in
`stdlib_defs.mtlx` and all 3,657 element names satisfy the strict grammars.

## 5. LightUSD changes

Branch `mtlx-conformance` (off `core-refactor`): new `src/core/mtlx-resolve.{hh,cc}` (strict
values and names, scoped attributes, tokens, XInclude expansion, nodedef resolution, canonical
dump), `tests/core/test_mtlx_lean_vectors.cc`, `tests/core/lmtlxinfo.cc`. The existing
`MtlxDocument` loader and its consumers are unchanged and do not yet use the new resolver.

## 6. Open items

- Prove graph flattening preserves denotation.
- Route LightUSD's `MtlxDocument`, the `.mtlx` composition layer and Tydra through
  `mtlx-resolve` (today XIncludes, namespaces and nodedef defaults are still ignored there).
- Version upgrade, units and look/assignment elements.
- Phases 2-4.

## 7. How to reproduce

```sh
scripts/setup-oracle.sh
cmake -S . -B build -DMTLXSPEC_REQUIRE_FULL_SUITE=ON \
  -DLIGHTUSD_ROOT=<LightUSD> -DLIGHTUSD_BUILD_DIR=<LightUSD>/build_ninja \
  -DMATERIALX_ROOT=<MaterialX> \
  -DORACLE_PYTHON=python3 -DORACLE_PYTHONPATH=$PWD/build/materialx-oracle/site-packages
ctest --test-dir build --output-on-failure
```
