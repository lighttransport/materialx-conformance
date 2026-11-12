# Source-preserving graph-call flattening — 2026-11-12

`MtlxSpec.Graph` now includes `flattenCallSources`, alongside the existing value-bound
`flattenCall`. It namespaces the implementation body first, then replaces mapped body interface
references with the original call-node `Src`: a literal, caller interface, or caller node output.
Unmapped or absent interface bindings stay explicit interface sources. Caller node references are
left in caller scope, while implementation-internal node references are already namespaced.

`Test.GraphFlatten` adds a connected input regression. The caller binds the call input to
`seed.out`; after flattening, the copied implementation node still has a node-port connection to
`seed.out`, and its output evaluates to the same concrete value used by the graph-call denotation
regression. The current theorem does not yet establish the general denotation equivalence between
`graphCallSemWithInputs` and `flattenCallSources`; fuel growth through caller dependencies and
composition with rewritten caller nodes remain open.

Verification:

- `lake build MtlxSpec mtlxspec-test` — pass.
- `lake exe mtlxspec-test` — pass.
- `ctest --test-dir build --output-on-failure` — 19/19 pass in 143.17 seconds with all required implementations enabled.
- `node pages/build.mjs` — pass.
- `git diff --check` — pass.
