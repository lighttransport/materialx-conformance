# Legacy shader/shaderref upgrade fidelity

Status: RESOLVED 2026-11-14 (kept for history).

LightUSD's `shader`/`shaderref` conversion had been shaped by the two TestSuite fixtures and differed
from the reference on four authored fixtures (shader inputs copied onto the node, unreferenced shaders
materialised, graph-bound inputs on the node, override values dropped, `materialinherit` kept as a
node). `src/core/mtlx-dom.cc` now ports the reference steps directly: 1.23 to 1.24 `shadername`,
1.24 to 1.25 `graphname` to `opgraph`, 1.26 to 1.34 (`opgraph` to `nodegraph`, `shader` to `nodedef`,
`opgraphnode` parameters to connections, nodedef assignment, bindinputs, `geomattr` to `geomprop`,
udim sets), 1.35 to 1.36 (`geomname` `*`, filename tokens, overrides, material/look inheritance), 1.36
to 1.37 (nodedef `type` to an `out` output, removal of legacy shader nodedefs) and the 1.37 to 1.38
conversion of materials to material nodes (unique node names, bindparam/bindtoken, removal of materials
without shaderrefs). All eight authored fixtures and the five TestSuite fixtures are identical to the
reference and the allowlist is empty. One reference quirk is reproduced on purpose: `parameter`
children are not value elements, so only `input` publicnames bind overrides.
