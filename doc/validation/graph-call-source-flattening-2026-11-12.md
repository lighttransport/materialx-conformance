# Source-preserving graph-call flattening — 2026-11-12

`MtlxSpec.Graph` now includes `flattenCallSources`, alongside the existing value-bound
`flattenCall`. It namespaces the implementation body first, then replaces mapped body interface
references with the original call-node `Src`: a literal, caller interface, or caller node output.
Unmapped or absent interface bindings stay explicit interface sources. Caller node references are
left in caller scope, while implementation-internal node references are already namespaced.

At the initial source-preserving transform addition, `Test.GraphFlatten` added a connected input
regression. The caller binds the call input to
`seed.out`; after flattening, the copied implementation node still has a node-port connection to
`seed.out`, and its output evaluates to the same concrete value used by the graph-call denotation
regression. At that point, the general denotation equivalence between `graphCallSemWithInputs` and
`flattenCallSources` remained open; the later source-preserving denotation update below records the
proof added afterward.

Verification:

- `lake build MtlxSpec mtlxspec-test` — pass.
- `lake exe mtlxspec-test` — pass.
- `ctest --test-dir build --output-on-failure` — 19/19 pass in 143.17 seconds with all required implementations enabled.
- `node pages/build.mjs` — pass.
- `git diff --check` — pass.

## Source-preserving denotation update — 2026-11-12

`evalNode_sourceBind_denotes_forward` and `_reverse` now prove denotation preservation for a copied
body whose mapped interface sources remain in caller scope. The proof lifts successful caller
source evaluations to a common fuel, so connected dependencies may be deeper than the body node.
`Denotes_graphCall_flattenCallSources_output_iff` connects that simulation to a named node-port
output of a graph-call implementation. `Denotes_flattenCallSources_caller_equiv` proves both
directions for declared caller nodes when the call-output contract is bidirectional and caller
lookups and dependencies satisfy the stated conditions. `Test.GraphFlatten` now proves the mapped
`seed.out` source survives flattening, matches the call's evaluated interface, and retains the
named implementation output denotation.

The theorem still takes the source-denotation correspondence as a premise. It does not derive that
correspondence for arbitrary caller graphs from acyclicity or another graph well-formedness
condition.

Verification for this update:

- `lake build Test.GraphFlatten` — pass (3,152 Lean jobs).
