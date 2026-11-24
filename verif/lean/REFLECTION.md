# Reflection table: Lean ↔ implementation

One row per reflected definition. "Vectors" are the committed `tests/generated/lean/*.inc`
tables replayed by LightUSD's `tests/core/test_mtlx_lean_vectors.cc` (ctest
`core_test_mtlx_lean_vectors`). "Dump" is the three-way byte comparison of the canonical
resolved-document dump (`tests/run-dump-diff.py`).

| Lean | LightUSD (`src/core/mtlx-resolve.cc`) | Test |
| --- | --- | --- |
| `validNameChars`, `refValidNameChars` | `IsValidMtlxName`, `IsReferenceValidMtlxName` | `MTLX_NAME` vectors (30 rows) |
| `parseValue`, `parseDec`, `parseInt`, `fields`, `parseStrArray` | `ParseMtlxValue` (`ParseFloatToken`, `ParseIntToken`, `Fields`, `SplitStringArray`) | `MTLX_VALUE` vectors (88 rows) |
| `defaultValue` | `DefaultMtlxValue` | `MTLX_DEFAULT` vectors (20 rows) |
| `parseXml`, `decodeEntities` | `ParseMtlxXml`, `DecodeEntities` | every vector with XML input; dump |
| `scopedAttr`, `activeColorSpace` | `ScopedMtlxAttr`, `ActiveMtlxColorSpace` | `MTLX_SCOPE` vectors; dump |
| `resolvedFilename`, `tokenSubsts`, `substTokens` | `ResolvedMtlxFilename` | `MTLX_SCOPE` vectors; dump |
| `expand`, `importLibrary`, `distribute`, `qualifyName`, `addUnique` | `ExpandMtlxIncludes`, `ImportLibrary`, `AddUnique` | `MTLX_INCLUDE` vectors (7 rows); dump on `tests/fixtures/include` |
| `NodeDef.ofElem`, `activeInputs`, `activeOutputs`, `outTypeOf` | `MtlxLibrary::AddNodeDef`, `ActiveInputs`, `ActiveOutputs`, `OutType` | `MTLX_DUMP` vectors; dump |
| `Port.ofElem`, `activeInputs` (geometry-property metadata) | `MtlxLibrary::AddNodeDef`, generated standard nodedef table, `MtlxDocument` defaults | Lean parsed/inherited metadata proofs; `stdlib_geometry_defaults` compares all 703 definitions and 145 geometry defaults; native standard-UV flatten regression |
| `Gen.OpsVec.stdlibGeomprops` | `MtlxDocument::FlattenNodeGraph` standard geometry-definition lookup | `stdlib_geometry_defaults` compares all nine definitions with vendored XML; native UV, world-position and document-override regressions |
| `Gen.OpsVec.stdlibGeomprops`, `GeomPropDef.ofElem`, `inputSrcWithGeomDefs`, `transformSpace3Q` | LightRT `apply_stdlib_geometry_defaults`, `transform_space`, `eval_node` | evaluator checks UV0, object/world positions, normals/tangents, overrides, shared nodes and unsupported indices; Lean models affine point/direction transforms and the normal inverse-transpose step |
| — (native texture-coordinate routing) | LightRT `eval_image` | authored UV, zero-footprint, connected/nonlinear coordinate, varying tiling, position and UDIM seam regressions; finite differences do not cover normal, tangent or arbitrary geomprop derivatives |
| `versionCompatible`, `parseNodeVersion` | `VersionCompatible`, `ParseNodeVersion` | `MTLX_RESOLVE` vectors |
| `resolveStrict`, `resolveRef`, `resolveRough`, `lookupKeys`, `findNamed` | `MtlxLibrary::ResolveStrict`, `ResolveReference`, `ResolveRough`, `Candidates`, `FindNamed` | `MTLX_RESOLVE` vectors (17 rows); dump |
| — (typed nodegraph validation) | LightUSD `ResolveMtlxGraph`, `ResolveMtlxGraphs`, `MtlxDocument::ResolveNodeGraphs` | `MTLX_GRAPH_RESOLVE`: nodedef category/output/input signature checks, scoped namespace lookup, interface and sibling-graph binding, dependency order, and node/cross-nodegraph cycle rejection (11 cases, including external-library resolution and implementation-linked interfaces) |
| `evalNode_sem_congruent`, `Denotes_sem_congruent` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | A pointwise-equivalent node implementation preserves every evaluated output and its denotation; this is a congruence lemma for future graph inlining proofs |
| `allSome_at_common_fuel`, `evalNode_callSite_rewrite_denotes_forward`, `evalNode_callSite_rewrite_denotes_reverse`, `Denotes_flattenCall_caller_equiv` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | Caller denotations are equivalent across call-site rewriting for closed caller dependencies and a bidirectional call-output denotation contract; a finite-input helper reconciles different depths. `Test.GraphFlatten` proves a concrete one-level depth shift in both directions |
| `flattenCallSources`, `bindIfaceSourceGraph`, `graphCallSourceMap`, `evalNode_sourceBind_denotes_forward`, `evalNode_sourceBind_denotes_reverse`, `Denotes_inlineIfaceSources_into_congruent` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | The alternate flattening transform preserves mapped call inputs as literal, interface, or node-port sources. Forward and reverse body simulations preserve denotation when copied sources match body-interface values; a connected-node regression checks the source remains connected |
| `GOutput`, `evalSource`, `evalGraphOutput`, `graphCallSem`, `graphCallSemWithInputs`, `Denotes_graphCallSem_call_iff`, `Denotes_graphCallSemWithInputs_call_iff`, `Denotes_graphCall_flattenCallSources_output_iff`, `Denotes_flattenCallSources_caller_equiv` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | Named graph outputs resolve literals, interface values, or node ports; the source-preserving flatten theorem connects evaluated call inputs to copied body interfaces and proves named output denotation at the copied body port. Caller-node equivalence follows from a bidirectional call-output contract, preserved lookups and closed caller dependencies. `Test.GraphFlatten` checks `out -> pass.out`, a caller node-port input feeding the body interface, and the flattened output |
| `dumpDoc` | `DumpMtlxDocument` | `MTLX_DUMP` vectors (3 documents); dump over 252 corpus files |
| `evalNode`, `Denotes.unique`, `denotes_total` | LightRT `eval_node` / `eval_input` (memoised demand evaluation) | proofs; `mtlxspec-test`; every multi-node `MTLX_EVAL` vector |
| `stdNode` EXT-001 cases (`lighttransport:certified_*`, `...:certified_albedo_lookup_v1`) | — (vendor-namespace nodes not implemented in the reference or LightRT yet) | Lean-only vectors `Test/ExtensionOps.lean`; `authored-extension` allowlist class in dump-diff |

## Node evaluation: Lean ↔ LightRT

`MTLX_EVAL` vectors (`tests/generated/lean/mtlx-eval.inc`, 1,157 exact rows, and `mtlx-eval-approx.inc`, 263 approximate rows (tolerance 1e-4)) are replayed by LightRT's
`examples/mtlxrender/tests/lean_vectors.c` (`make test-lean`): each row is a nodegraph body that
goes through LightRT's XML reader, document builder and evaluator. Two rows are generated for
every standard-library definition of a modelled category (no inputs set; every input set), plus
157 hand-written operator cases and 99 noise cases at authored coordinates.

| Lean (`MtlxSpec/Ops.lean`, `Eval.lean`) | LightRT (`examples/mtlxrender`) | Test |
| --- | --- | --- |
| `buildGraph`, `inputSrc` (nodedef defaults) | `apply_stdlib_defaults`, `find_std_nodedef` in `mtlx_doc.c`; table `mtlx_stdlib_defs.inc` generated by `Gen.Vectors.Ops.stdlibTable` | defaults-only `MTLX_EVAL` rows (one per definition) |
| `bzip` (float broadcast) | `binop` | add, subtract, multiply, divide, min, max, modulo rows |
| `matMul`, `matTranspose`, `det3` | `OP_MULTIPLY` matrix branch, `OP_TRANSPOSE`, `matrix_determinant` | matrix rows |
| `moduloQ`, `floorQ`, `ceilQ`, `roundQ`, `signQ` | `f_mod`, `u_floor`, `u_ceil`, `u_round`, `u_sign` | math rows (halfway `round` cases included) |
| `clampQ`, `smoothstepQ`, `remapQ`, `contrastQ` | `OP_CLAMP`, `OP_SMOOTHSTEP`, `OP_REMAP`, `OP_CONTRAST` | adjustment rows |
| `mixQ`, `blend`, `burnQ`, `dodgeQ`, `screenQ`, `overlayQ` | `OP_MIX`, `OP_PLUS`, `OP_MINUS`, `OP_DIFFERENCE`, `OP_BURN`, `OP_DODGE`, `OP_SCREEN`, `OP_OVERLAY` | blend rows |
| `merge`, `overOp`, `inOp`, `maskOp`, `matteOp`, `outOp`, `disjointOverOp` | `OP_OVER`, `OP_IN`, `OP_MASK`, `OP_MATTE`, `OP_OUT`, `OP_DISJOINTOVER` | merge rows |
| `premult`, `unpremult`, `luminance`, `saturate` | `OP_PREMULT`, `OP_UNPREMULT`, `OP_LUMINANCE`, `OP_SATURATE` | compositing/adjustment rows |
| `convertChans`, `switchIndex`, `stdNode` extract/combine/separate/conditionals | `OP_CONVERT`, `OP_SWITCH`, `OP_EXTRACT`, `OP_COMBINE2..4`, `OP_SEPARATE`, `OP_IFGREATER`, `OP_IFGREATEREQ`, `OP_IFEQUAL` | channel and conditional rows |
| `hashInt2`, `hashInt3`, `bjmix`, `bjfinal`, `rotl32` (`MtlxSpec/Noise.lean`) | `mx_hash_int2`, `mx_hash_int3`, `mx_bjmix`, `mx_bjfinal`, `mx_rotl32` | every noise row (a wrong hash bit changes the gradient) |
| `perlin2With`, `perlin3With`, `gradient2`, `gradient3`, `fade`, `bilerp`, `trilerp` | `vnoise2`, `vnoise_channel`, `gradient2`, `mx_gradient`, `mx_fade`, `mx_trilerp` | `noise2d`/`noise3d` rows, float and three-channel, at 6 + 5 dyadic points |
| `fractal`, `perlinAt` | `OP_FRACTAL2D`, `OP_FRACTAL3D` | `fractal2d`/`fractal3d` rows |
| `cell2`, `cell3`, `bitsTo01` | `OP_CELLNOISE2D`, `OP_CELLNOISE3D` | `cellnoise2d`/`cellnoise3d` float rows |
| `unifiedNoiseAtJitter`, `unifiedWorleyDistanceAtJitter` | LightRT `OP_UNIFIEDNOISE2D` / `OP_UNIFIEDNOISE3D` | eight default-jitter vectors, six 501/500 rotation cases, two 5/4 2D half-turn cases, selected 2D Perlin/Cell and 3D Perlin/Cell/Fractal binary32 rotations at jitter 1.12345, 2D Fractal at jitter 1.12345 and 1.25, 3D Fractal at jitter 1.25, Worley Distance at jitter 1.25, and 2D/3D Worley Solid at jitter 1.25; arbitrary jitter-angle coverage remains open |
| `srgbTextureToLinear`, `linearToSrgbTexture`, `gammaColorToLinear`, `gammaColorToLinearColor4`, `g18Rec709ToLinear`, `g22Rec709ToLinear`, `rec709DisplayToLinear`, `g22Ap1ToLinRec709`, `adobeRGBToLinRec709`, `gammaColorToLinear_channel_nonneg`, `gammaColorToLinearColor4_alpha`, `colorMatrix3Apply`, `acescgToLinRec709Matrix`, `linAdobeRGBToLinRec709Matrix`, `colorMatrix3ApplyColor4`, `sampleClosest1D`, `sampleLinear1D`, `sampleCubic1D`, `sampleImage2D`, `sampleImage2DGrad`, `textureFootprintOffsets`, `TextureMipRounding`, `textureMipDownsample`, `textureMipPyramid`, `sampleTextureMipPyramid`, `textureMipLevels`, `textureMipMapLevelCount`, `tiledImageCoordinates`, `catmullRomWeight`, `addressTexelIndex` (`MtlxSpec/Texture.lean`) | `srgb_to_linear_f`, `linear_to_srgb_f` in LightRT `color.c`; `texcache_build_mips`, `texcache_sample_trilinear`, `texcache_lod_from_grad`, `texcache_sample_nearest_address`, `texcache_sample_address`, `texcache_sample_cubic_address`, `texcache_sample_address_grad_filter` in `texture.c`; `eval_image` tiled-coordinate transform and filter dispatch in `mtlx_eval.c` | Lean proves decode branch equations, endpoints and normalized-input range, plus encode branch equations, black/white endpoints and the [0,1] input clamp. `Test.Main` checks exact-rational sub-texel dispatch, 4×4 wide-footprint averaging, odd-edge round-down/up mip generation, and trilinear LOD clamping. Exact matrix tests cover cmlib ACEScg and linear AdobeRGB transforms to Rec.709 with alpha preservation; real-valued definitions model the gamma 1.8/2.2/2.4 Rec.709 curves and gamma-2.2 AP1 / gamma-563/256 AdobeRGB matrix compositions. LightRT `make test-texture` checks the cmlib color matrices and gamma-before-matrix graphs through its MaterialX evaluator and native round-up pyramid generation in linear RGBA, sRGB-before-filtering, and gradient-based LOD; LightUSD `tool-lusdrender-texture-sampling` still checks only derivative sampling. Both also cover decode/encode branches, clamping, 128/255 decode, UV orientation, tiledimage transform, zero-size fallback, and closest/linear/Catmull–Rom sampling. The selected cmlib matrices are implementation data; broader color management remains open. Mip policies are implementation choices, not MaterialX requirements. The chosen cubic kernel is likewise an implementation policy because the spec does not define one; the existing derivative path remains bounded supersampling. |
| `worley2Squared`/`worley3Squared`, `worley2Solid`/`worley3Solid`, `cell2Vec3`/`cell3Vec3` | `mx_worley_noise_float` / `_vec2` / `_vec3` in reference `mx_noise.glsl` | 10 approximate 2D/3D Distance and Solid-style Worley vectors (1e-4 tolerance) |
| `OpsReal` (`power`, `sqrt`, `exp`, `ln`, trig, `atan2`, vector normalize/magnitude/distance, `rotate2d`, `range`, `reflect`, `refract`, `place2d`, `trianglewave`, HSV, ramps/splits, circle, line) | LightRT `mtlx_eval.c` | 98 non-unified approximate `MTLX_EVAL_APPROX` vectors (1e-4 tolerance) |
| `stdNode` against `stdlib_ng.mtlx` | — (reference data, evaluated in Lean) | `nodegraph_formulas`: 178 agree, 16 `switch` differences allowlisted (LEAN-203) |
| `checkerboardFactorQ`, `checkerboardR` (`MtlxSpec/Ops.lean`) | `OP_CHECKERBOARD` in LightRT and LightUSD vendored `mtlx_eval.c`; `ND_checkerboard_color3` constant folder | Four exact and four approximate cases check even/odd cells, fractional offset subtraction, and negative-coordinate floor/modulo behavior. Native vectors exposed and now cover the previous parity and offset-sign differences. |
| `gridFactorQ`, `gridR` (`MtlxSpec/Ops.lean`) | `OP_GRID` in LightRT and `ND_grid_color3` constant folder | Seven exact and seven approximate cases check floor-based modulo at negative UVs, stagger selection, subtractive offsets, and strict thickness boundaries. They catch the C `fmod` sign mismatch. |
| `crosshatchFactorQ`, `crosshatchR` (`MtlxSpec/Ops.lean`) | `OP_CROSSHATCH` in LightRT and `ND_crosshatch_color3` constant folder | Six exact and six approximate cases check both diagonal segments, their empty region, negative-coordinate modulo, subtractive offset and staggered rows. The rational proof compares squared distances to `2 × thickness²`. |
| `hexagonFactorQ` (`MtlxSpec/Ops.lean`) | `OP_HEXAGON` in LightRT and `ND_hexagon_float` constant folder | Four exact and four approximate cases cover center, radius vertex, outside, and translated center. `LEAN-208` records that the reference graph feeds a negative residual to `sqrt` and depends on NaN comparison behavior. |
| OpenPBR mixture and coat estimates (`MtlxSpec/OpenPBR.lean`) | `NG_open_pbr_surface_surfaceshader` in vendored and current MaterialX `open_pbr_surface.mtlx` | Lean mix-tree evaluation proves diffuse/subsurface/transmission coefficients equal their closed forms; coat F0/Kcoat and per-channel Emetal/Edielectric/Ebase/base-darkening/coat-attenuation formulas have unit-range proofs; 10 exact example-material vectors; structure and drift gates pass; full responses and native parity remain open |
| OpenPBR coat IOR and roughness remaps (`openPbrCoatRelativeIor`, `openPbrCoatedSpecularIor`, `openPbrCoatedSpecularRoughness`) | LightRT `extract` in `examples/mtlxrender/bsdf.c`; LightUSD vendored copy and Tydra/bridge routing | Lean proves coat-weight endpoints, relative IOR ≥ 1 for positive inputs, and the roughness unit bounds. `openpbr_structure` checks every reference graph input; native furnace checks three numeric cases; MaterialXView compares four controlled coat cases. Broader BSDF and coat parity remain open. |
| OpenPBR dielectric base and coat response | LightRT `materialx_ggx_directional_terms`, `specular_closure_response`, `eval_reflection_split`; LightUSD vendored copy | Existing MaterialX Fresnel/GGX point vectors validate the closure; OpenPBR base and coat are compared to that closure at multiple views and weighted IORs. Furnace and sampling-vs-quadrature tests cover the OpenPBR path; the MaterialXView image gate covers dielectric cases. The mixed-metal and thin-film base paths remain approximate. |
| OpenPBR metal/dielectric base mixture | LightRT `extract` and `eval_reflection_split`; LightUSD vendored copy | The metal and dielectric weight identities are modeled in `MtlxSpec/OpenPBR.lean`. Point tests compare weighted generalized-Schlick and dielectric closure mixtures across metalness, view, and light directions; white-furnace and sampling checks cover mixed and full metal. MaterialXView cases cover weighted, tinted, uncoated and zero-film materials. Positive-thickness film and full layered parity remain open. |
| `uniformEdf`, Beer–Lambert, extinction, single-scattering albedo, volume source, Henyey–Greenstein, light emission, `ggxD`, `ggxG2` (height-correlated Smith), Schlick/generalized Schlick, dielectric and conductor Fresnel, qualitative/EON Oren–Nayar, Burley diffuse bounds/nonnegativity, LightRT's height-correlated isotropic GGX response model, sheen, `mixBsdf`, `layerBsdf` (`MtlxSpec/Bsdf.lean`) | LightRT `bsdf.c` has a simplified OpenPBR-style model; five generated vectors cover its isolated isotropic dielectric GGX response | Lean proofs for EDF/VDF identities, albedo bounds and volume-source positivity, GGX distribution nonnegativity, evenness under either tangent-slope sign reversal, and G2 symmetry/nonnegativity; Schlick endpoints/dip and bounds between endpoint reflectances on the unit cosine range; Oren–Nayar A/B coefficient ranges; mix endpoints/complement symmetry/response positivity, layer associativity/positivity, distribution over mixes, conditional per-channel fraction-budget preservation for mixing and finite layer stacks, product-form stack transmittance, transparent-layer identities, and total internal reflection, EON zero-roughness endpoints, Burley diffuse normal-incidence Lambertian limit, reciprocity and factor bounds/nonnegative BRDF for physical unit-range inputs, sheen distribution/response nonnegativity and response reciprocity, and EON single-/multi-scatter reciprocity. The LightRT isotropic Smith term is proved equal to PBRSpec G2 for unit upper-hemisphere directions. LightRT `6222caa` avoids duplicate dielectric Fresnel sampling between the Standard Surface specular and transmission branches; a 50,000-sample regression failed before the fix, and Standard Surface glass now matches MaterialXView at RMSE 0.009449. Full response parity remains open because these point vectors do not cover coat, sheen, general transmission or LightUSD GPU paths. |

LightUSD's constant folder (`src/tydra/render-converter-mtlx-eval.cc`) replays all 263
approximate evaluation vectors, including 2D/3D Worley Distance and Solid styles. LightRT replays
all 263 approximate vectors, including checkerboard, grid, crosshatch, hexagon and all 86 unified-noise cases.

`evalGraphInputs_total_of_wellRanked`, `graphCall_inputs_total_of_wellRanked`, and `DenotesGraphOutput_flattenCallPorts_equiv_of_wellRanked` in `MtlxSpec/Graph.lean` derive successful call input evaluation, the dependency region and caller closure from a ranked caller, total ordinary operation semantics and non-call operations outside the call. `Test.GraphFlatten` proves a connected, multi-output example including a downstream value. Namespace and sentinel freshness, output declarations and ordinary semantic totality remain explicit assumptions; this is not general flattening preservation.

`evalNode_total_below`, `evalGraphInputs_total_of_local_sem`,
`graphCall_inputs_total_of_local_sem`, and
`DenotesGraphOutput_flattenCallPorts_equiv_of_local_sem` in
`MtlxSpec/Graph.lean` restrict totality to declared nodes below the call's
rank. `Test.GraphFlatten` checks a partial downstream operation and preserves
a concrete downstream output; lower-ranked unrelated nodes and arbitrary
arguments/outputs are still covered by the assumption.

`GraphUpstream`, `evalNode_total_region`,
`graphCall_inputs_total_of_reachable_sem`, and
`DenotesGraphOutput_flattenCallPorts_equiv_of_reachable_sem` in
`MtlxSpec/Graph.lean` restrict totality to transitively connected caller nodes.
`Test.GraphReach` checks a connected output alongside an unrelated, lower-ranked
node with undefined semantics. Totality for every input and output of reachable
nodes and the existing single-call/freshness conditions remain assumptions.

`GraphDemand`, `evalNode_total_demand`,
`graphCall_inputs_total_of_demanded_sem`, and
`DenotesGraphOutput_flattenCallPorts_equiv_of_demanded_sem` in
`MtlxSpec/Graph.lean` restrict the semantic-success premise to demanded node
ports and evaluated argument lists. `Test.GraphReach` demonstrates partial
semantics for unused ports and inputs; typing and structural assumptions
remain separate.

`VerifiedPortFlattenStep`, `VerifiedPortFlattenSequence`, and their
`preserves` theorems in `MtlxSpec/GraphSequence.lean` compose actual
port-aware rewrites when each step carries the single-call theorem's semantic
and structural premises. `Test.GraphTwoCalls` checks two distinct calls with a
dependency between them. It does not derive those premises for arbitrary
nested or same-operation calls.

`graphOutputValue_sem_on_graph`,
`graphCallSemWithInputs_idempotent_on_body`,
`graphCall_flattenCallPorts_route_contract_same_op`,
`DenotesGraphOutput_flattenCallPorts_same_op`, and
`DenotesGraphOutput_drop_unused_call_semantics` in
`MtlxSpec/GraphSameCall.lean` retain shared operation semantics while one call
site is flattened. `GraphSequence.lean` composes these steps, and
`Test.GraphSameCall` checks two dependent instances with one operation. Nonrecursive implementation bodies and the structural and
input-evaluation premises remain explicit.

`graphCall_inputs_total_of_demanded_wrapped_sem` and
`VerifiedPortFlattenStep.retainSameOp_ranked` in `MtlxSpec/GraphSequence.lean`
derive successful input evaluation, upstream closure and caller closure from a
ranked caller even when a demanded upstream operation is the same graph call.
`Test.GraphSameCall` flattens the downstream of two dependent same-operation
calls first, while the upstream call remains, and proves the result is 6. The
wrapped semantics must succeed on the demanded argument lists; a ranking,
freshness, nonrecursive body and declared output references remain premises.
This does not derive a flattening sequence for arbitrary typed graphs.

`MtlxSpec/GraphFresh.lean` constructs an injective copied-node namespace and a
separate missing-source sentinel, both fresh with respect to the caller, for
any finite caller graph. Its acyclic repeated-call step derives those freshness
obligations and a valid rank rather than requiring supplied witnesses. Demanded
semantic progress, nonrecursive body and declared output references are still
premises. The name construction belongs to the Lean model; it does not establish
that native flattening uses the same naming scheme.

`MtlxSpec/GraphFlattenCheck.lean` adds a computable single-step constructor:
it selects a caller node, rejects the same operation in any stored body node,
checks caller inputs and outputs, and requires successful rank discovery. It
then generates fresh names and rewrites the graph. A soundness theorem derives
output preservation under explicit semantic soundness and demanded-progress
contracts. The procedure does not resolve a nodedef or verify that the supplied
body is its implementation, check body input/output types, or prove general
multi-step flattening. It is a Lean model, not the native implementation.

`MtlxSpec/GraphBodyCheck.lean` adds a stricter single-step entry point that
checks every stored body input and output refers to an existing body node or
an explicitly mapped existing call input, and rejects dependency cycles.
Proofs characterize accepted source bindings and exclude first-match cycles;
success also implies the earlier checked step succeeded. Node output-port names,
body types and implementation resolution are not checked. This conservative
entry point rejects fallback interface bindings that are not explicitly mapped.

`MtlxSpec/GraphBodyTyping.lean` adds type checking for stored body input
bindings and outputs. Mapped interfaces are checked against the selected call
input's declared type and caller source; body node connections are checked
against source output signatures, and body outputs against the call operation's
output signature. A reflection theorem describes exactly those checked facts.
The stricter constructor also runs the prior body and caller checks. It does not
check required-input or declared-output coverage, resolve the implementation, or
establish the operation's semantic contracts.

`MtlxSpec/GraphCoverage.lean` strengthens the checked constructor with
coverage of every active nodedef input for caller and body nodes and every
active output of the selected call definition, including inherited ports.
These are resolved-graph checks: defaulted inputs must already be materialized
as bindings. Proofs characterize input coverage and guarantee that each
resolved call output selects a body output. This does not resolve the selected
body, check inherited-definition cycles, or prove semantic operation contracts.

`MtlxSpec/GraphImplementation.lean` connects checked flattening to a narrow
document subset: exactly one untargeted direct `nodegraph` with an exact
`nodedef` name. It builds nodes with the existing `buildGraph`, requires every
recognized node to be built, parses supported direct output sources, derives
identity interface mappings and invokes the checked constructor. The selection
and delegation are proved, and a document-shaped fixture is tested. Target
selection, namespaces, linked `<implementation>` elements, unsupported input
forms and full fidelity of the existing document builder remain outside this
result; its semantic contracts still apply.

The direct document adapter now rejects authored input channel selectors,
nodegraph references, conflicting source attributes, duplicate inputs and
inputs absent from the resolved nodedef, as well as output channel selectors.
This avoids silently dropping forms that `buildGraph` does not interpret. These
checks define a conservative subset; they are not full MaterialX document
validation or channel-selection support.

`magnitudeQExact` computes vector norms whose squared norm has a rational
square root; `magnitudeQExact_eq_real` proves each result agrees with the
real-valued norm. `stdNode` uses it for vector2/3/4 magnitude. Irrational
results remain undefined in the rational evaluator.

`Check.GraphImplementationCorpus` runs the document-selected constructor over
the vendored standard graph library with default-valued synthetic callers. The
CTest gate ratchets graph selection, construction and structural acceptance,
and compares outputs before and after flattening on default-valued callers and
two synthetic input sets (falling back to defaults for unsupported types).
Mutually undefined results are reported separately; this sampled comparison
does not prove operation semantic contracts or native parity.

`radicalSem` represents irrational vector magnitude as a symbolic root, and
`radicalMagnitude_correct` proves the squared-norm root denotes the real norm.
The vendored flattening gate compares symbolic results as a fallback when both
rational evaluations are undefined; it checks representation equality and does
not establish total evaluation of general irrational expressions.

The corpus gate also routes a synthetic float input through an upstream add
node and checks the flattened graph against the original body output. This
exercises connected input rewriting on real vendored graph definitions, with
undefined results recorded separately.

For float outputs, the corpus additionally routes the call into a downstream
add node and compares that consumer's result after flattening. It computes the
baseline from the unflattened body result followed by the consumer operation.

The direct adapter also checks authored node, input and graph-output types
against resolved nodedef ports, and rejects duplicate graph output names. It
retains explicit-nodedef resolution semantics when a node category differs
from the named definition.

`MtlxSpec/GraphLinkedImplementation.lean` extends checked construction to a
unique untargeted `<implementation>` linked to a unique top-level nodegraph.
It rejects ambiguous candidates and proves selection/delegation facts. The
corpus gate resolves two vendored standard-surface nodedef links to their shared
graph, without claiming that graph has been flattened or evaluated. Target and
namespace resolution remain unsupported.

`VerifiedPortFlattenSequence.outputs_agree` proves that any two verified
sequences from a common state agree on every named output, and
`preserves_drop_unused` combines sequence preservation with removal of a
now-unused graph-call semantics wrapper. The same-operation regression now
flattens dependent calls in both orders, shows both final node and output
lists coincide in this example, and proves the reverse-order result is 6 after
dropping the wrapper. These results assume both sequences are independently
verified; they do not prove arbitrary flattening orders are valid or terminate.

`MtlxSpec/GraphOrder.lean` proves that permutations of a graph's node
declarations preserve node evaluation at each fuel bound and named graph-output
denotation when declarations with the same name are identical. Unique node
names imply this condition, and a supplied `WellRanked` ranking is preserved
by permutation. With total operation semantics, ranked declared nodes evaluate
to the same value in either order. `Test.GraphOrder` checks a reversed dependency
list and demonstrates that distinct duplicate-name declarations can change
first-match evaluation. This is declaration-order independence for the
existing recursive evaluator; it does not prove equivalence of arbitrary
execution schedules or derive operation totality from MaterialX typing.

`MtlxSpec/GraphTyping.lean` links `Val.hasType`, declared input/output types,
and first-match graph evaluation. It proves successful source and input
binding evaluation preserves declared types and input-name order, and derives
demanded-operation success from output soundness and shape-aware progress on
well-typed arguments. `graphInputs_total_of_typed` proves successful inputs for
a ranked node under those contracts; `retainSameOp_typed` applies the result to
a repeated-call flattening step. `Test.GraphTyping` uses a partial identity
operation that rejects boolean or missing arguments and proves a connected
float graph succeeds while a boolean literal fails the typing condition. The
signature mapping, operation soundness and progress, ranked caller, and
flattening freshness and nonrecursive-body premises remain explicit. This is
not yet a proof that the full MaterialX standard library satisfies them.

`MtlxSpec/GraphResolvedTyping.lean` derives graph input/output signatures from
the same first-match nodedef library and inherited ports used by `buildGraph`
and `stdSem`. It proves successful literal and default parsing respects the
port type, constructed binding lookup matches first-match port lookup, and
reference resolution returns a library member. With unambiguous nodedef
names, every constructed first-match literal input has its resolved signature
type. `Test.GraphResolvedTyping` exercises authored and inherited defaults,
resolved outputs, and the actual float-add evaluator for arbitrary rational
inputs; it proves shape-aware float-add progress for the concrete signature. The model also proves output-type soundness for every successful float-add result.
Connection and interface type consistency, full operation contracts, and
uniqueness of arbitrary input libraries remain separate obligations.

The resolved typing model now proves shape-aware progress and successful-output
soundness through actual `stdSem` dispatch for any library definition resolved
to float add with the specified float inputs. A float-add-only library and graph
satisfy the corresponding graph soundness and progress contracts. Constructed
graph inputs are typed when their nonliteral connections are compatible;
literal type correctness follows from construction. A concrete two-node graph
exercises resolved nodedefs, a connected output and default inputs, proves the
contracts and evaluates to 2. The subset is float add only; compatible
connections, a supplied ranking and demanded output declarations remain
premises for the general constructed-graph result.

`MtlxSpec/GraphFloatBinary.lean` extends the typed-operation contracts to
float add, subtract, multiply, divide, modulo, min and max. It proves their
shared modeled dispatch, exact-rational result for two float inputs, result
type soundness, and shape-aware typed progress through `stdSem`. It derives
library- and graph-level contracts from active nodedef outputs. The regression
builds a mixed add-to-multiply graph from actual nodedefs, proves its connection
types and graph contracts, and evaluates `(2 + 0) × 3 = 6`. These are claims
about the existing rational semantics, not an independent proof of renderer
or zero-divisor parity. Other types, shapes, operation categories and general
connection/ranking assumptions remain open.

`MtlxSpec/GraphTypeCheck.lean` adds an executable Boolean input-type checker
for literals, interfaces and node-output connections. It proves source and
binding checks equivalent to their typing predicates, checker soundness for
`GraphInputsTyped`, and completeness under unambiguous node names and unique
input names. It also derives demanded output declarations, and combines the
checker with the proven float-binary library contracts and a supplied ranking
to prove a declared root output evaluates to a correctly typed value.
`Test.GraphTypeCheck` exercises the constructed mixed add/multiply graph,
invalid literals, missing nodes/ports, interfaces and duplicate input names.
The checker intentionally inspects all stored bindings, including shadowed
duplicates; a counterexample shows why its completeness needs uniqueness. It
is a Lean model checker, not a new LightUSD runtime validation feature; it does
not itself check required inputs, cycles, graph outputs or operation support.

`MtlxSpec/GraphRankCheck.lean` reflects the model's `WellRanked` predicate into
a Boolean checker and proves accepted ranks rule out dependency cycles. A
bounded iterative relaxation procedure computes a candidate and returns it
only after that checker accepts it; soundness is proved even for cyclic input.
The checker and successful discovery can discharge ranking obligations in
float-binary node-totality and repeated-call flattening, with their remaining
semantic and structural premises. `Test.GraphRankCheck` covers a reverse-order
chain, a mixed graph, cycles, missing nodes and bound/unbound interfaces.
`MtlxSpec/GraphRankComplete.lean` proves discovery succeeds whenever a valid
ranking exists and declarations are unambiguous, even when the supplied rank
values exceed the graph size. Under that condition, discovery succeeds exactly
when `WellRanked` has a witness. A shadowed duplicate demonstrates why the
unambiguous-declaration premise matters. `MtlxSpec/GraphAcyclic.lean` constructs a rank from the finite set of upstream
names and proves that, for unambiguous graphs, discovery succeeds exactly when
every source is bound and there are no dependency cycles. Discovery also
produces a dependency-first declaration order. Rejection can indicate a missing
node or unbound interface as well as a cycle. This is a Lean model procedure, not LightUSD's runtime
graph traversal.

`MtlxSpec/GraphOutputCheck.lean` checks every stored graph output against a
declared type and proves the selected first-match output is typed. Declarations
can be extracted from a chosen nodedef, with a proof that lookup agrees with
resolved, inherited nodedef outputs. Combined with input checks and successful
rank discovery, the float-binary subset has a unique correctly typed denotation
for each checked selected output, including literal and interface sources.
The checker also supplies an output-declaration premise for repeated-call
flattening. A separate coverage checker requires every declared name to select
an output, and its soundness combined with the type and ranking checks proves
unique typed denotation for every resolved declaration in the float-binary
subset. Tests cover inherited declarations, missing outputs, a mixed graph,
invalid sources and shadowed duplicates. Neither checker establishes that a
graph implements the chosen nodedef, or extends the operation/type scope of
the existing float-binary results.

The checked declared-output result also combines with declaration permutation:
for unambiguous node names, any permutation has the same unique typed output
denotation in the float-binary subset. A mixed graph is checked in both
declaration orders. This is invariance of the recursive evaluator, not a proof
of arbitrary scheduling or ranking-discovery completeness.

`GraphRankCheck` also computes a rank-sorted declaration order when discovery
succeeds. Proofs show the order is a permutation, no earlier declaration has a
stored input edge to a later declaration, and no earlier declaration depends
transitively on a later one under first-match evaluation. The reverse-chain
regression checks the concrete computed order. This does not prove discovery
complete, or implement an iterative topological evaluator.

Boolean-output `ifgreater`, `ifgreatereq` and `ifequal` now return the
comparison predicate directly, matching the MaterialX boolean nodedefs and
GLSL implementations, rather than requiring `in1` and `in2`. Generated vectors
exercise float, integer and boolean comparisons in LightRT; LightUSD's Tydra
constant-folder tests cover the same result shape and exact float equality.
The reference integer-to-boolean conversion graph now evaluates and agrees on
both corpus samples.

`mkVal_hasType` proves every value produced by the numeric constructor has its
declared type. Fixed-size aggregate results require an actual declared arity;
unsupported types such as `surfaceshader` return no result instead of an
ill-typed one-channel aggregate. Generated vectors explicitly mark these
cases unmodeled rather than treating a numeric placeholder as an oracle.

`lineFactorQ` models line classification with rational squared distances;
`lineR_eq_squared` proves the equivalent squared expression for the real
line model, and the native LightRT and Tydra tests cover selected cases.
The threshold for very short segments is inherited from the native model.
This does not prove floating-point or degenerate shipped-nodegraph parity.

`lineProjection_cast` proves the real and rational clamped projections agree
under rational coercion, including the short-segment branch. Together with
the squared-distance lemma, `lineQ_matches_real` proves agreement of the full
rational and real line models for all rational inputs. This does not establish
binary floating-point equality or the shipped graph's degenerate behavior.

`crosshatchFactorQ_negative_thickness` proves that negative rational thickness
always yields black, consistent with the underlying line nodes. Generated
vectors exercise both native evaluators, and the nodegraph comparison includes
a negative-thickness input on a diagonal.

`circleFactorQ` and `tiledCirclesFactorQ` model the shipped circle and
regular/staggered tiled-circles graphs over rationals. `circleQ_matches_real`
proves the circle classifier agrees with its real counterpart for all rational
inputs. The nodegraph checker compares two sample inputs per graph; generated
exact and approximate vectors exercise LightRT and Tydra.

`cloverleafFactorQ` and `tiledCloverleafFactorQ` model the graph's four-circle
cloverleaf and regular/staggered tiling over rationals. Sampled shipped-graph
comparisons and shared exact/approximate LightRT and Tydra vectors cover both
nodes. Full floating-point boundary equivalence remains open.

`tiledHexagonsFactorQ` models the regular/staggered tiled graph using
`hexagonFactorQ`. Two shipped-graph input samples agree; six exact and six
approximate vectors exercise LightRT and Tydra. The inherited LEAN-208
negative-square-root convention and binary32 boundary limits remain.

`sqrtQExact` supports scalar `sqrt` and vector `distance` when an exact
rational root is found. `sqrtQExact_sound` and `sqrtQExact_eq_real` prove
returned values are nonnegative exact roots and agree with real square root.
The procedure returns no result for irrational and negative inputs and is
proved complete for every rational square.

`GraphRealLine` instantiates the generic graph evaluator with a hand-constructed
real-valued line graph. Its noncomputable semantics proves equality with `lineR`
for squared segment lengths above `1e-12`; a concrete intermediate evaluates
to `√2`. The graph is not obtained from the MaterialX XML, and this proof
provides neither an executable irrational-number representation nor coverage
of the short-segment fallback or IEEE floating-point behavior.

`real_line_structure` checks the line model's node categories, types, ports,
connections, literals, output and clamp bounds against the vendored MaterialX
XML. It is a structural gate, not a proof about XML parsing or evaluation of
an arbitrary document.

`GraphRadical` extends the document-derived graph checker with exact symbolic
square-root intermediates for scalar `sqrt`, vector `distance` and float
`ifgreater` against a rational. `rootGtRat_correct` proves its comparison over
all rational inputs, while `Test.GraphRadical` checks irrational, boundary,
negative-root and unsupported-operation cases. The fallback is partial and is
not an IEEE-754 model.

`radicalGt_correct` proves scalar comparison for rational/root operands in
either order and for two roots. The symbolic fallback handles `ifgreater`,
`ifgreatereq`, and `ifequal`, validates branch output types, and can propagate
a root as a float branch result. `Test.GraphRadical` covers graph evaluation
with two irrational roots and conditional boundaries.

`ramplr`, `ramptb` and `ramp4` clamp UVs in the rational and real models;
Lean proves the one-dimensional ramps saturate at both endpoints. The
`nodegraph_formulas` gate compares all six ramp4 output types against their
shipped graphs on two samples. Eight exact and eight approximate boundary
vectors replay in LightRT and the Tydra constant folder.

`rangeR` now follows the shipped `NG_range` graph's signed reciprocal-gamma
remap and optional sorted-output clamp. LightRT and Tydra replay corrected
and added approximate vectors for gamma, extrapolation, optional clamping,
reversed bounds and color-valued parameters. Zero divisors and nonfinite
floating-point values are outside these vectors.

`trianglewaveQ` and `reflect3Q` match their real counterparts on all rational
inputs; `reflect3R_involutive` proves double reflection across a unit normal.
The shipped graph checker covers two samples of each definition, and seven
exact plus seven approximate vectors replay in LightRT and Tydra.

`place2dBy`, `place2dR` and `place2dRefR` model SRT and TRS operations with
the specification and shipped rotation conventions respectively;
`place2dRefR_eq_neg` proves their angle relationship. Corrected and added
approximate vectors cover both orders and selector boundaries in LightRT and
Tydra; zero-scale IEEE behavior is not established.

`colorcorrectLumaR` and `colorcorrectChannelR` model the graph's default ACEScg
luma and per-channel adjustment after hue conversion; neutral post-hue controls
are proved to preserve the input. Eight approximate vectors replay in LightRT
and Tydra, and saturation/mixed controls have MaterialXView image comparisons.
Full HSV equivalence and zero-gamma/nonfinite behavior remain open.

`powQExact` and `powQExact_sound_real` cover nonnegative rational bases and
integral exponents with zero-to-nonpositive powers excluded. The partial
`range` and `colorcorrect` dispatches use this exact subset. The shipped graph
checker covers scalar-gamma range and colorcorrect samples, including additional
half-gamma/nonzero-exposure cases; six exact vectors replay in LightRT.

`nthRootQExact_complete` proves discovery of every nonnegative rational nth
root, and `powQExact_complete` characterizes the resulting rational-power
success domain. `powQExact_sound_real` proves agreement with real exponentiation.
A proved bit-length shortcut handles very large root degrees; the graph gate
requires three exact square-root range/colorcorrect cases and six new exact
vectors replay in LightRT. Irrational and IEEE exceptional results remain
outside this exact model.

`inputSrcWithGeom` and `buildGraphWithGeom` bind nodedef `defaultgeomprop`
inputs from an explicit per-point geometry environment. Authored node connections
and values take precedence; an unavailable or ill-typed geometry value leaves the
binding unresolved. `evalInGraphWithGeom` exposes the same environment at graph
evaluation. `inputSrcWithGeom_default_typed` proves every resolved geometry
value has the nodedef input type. Kernel-checked tests cover an inherited-capable port
declaration, a geometry default, missing and ill-typed values, authored literal
override, and a complete graph evaluation. The environment abstracts geometry
sampling. The declaration-driven path adds `GeomPropDef`, `GeomRequest`,
`inputSrcWithGeomDefs`, `buildGraphWithGeomDefs` and `evalInGraphWithGeomDefs`.
It resolves a custom alias by its `<geompropdef name>`, passes the optional
underlying standard property, coordinate space and index to the sampler, and
preserves the declared input type. Kernel-checked regressions exercise a custom
`uv1` alias for texcoord index 1 in object space through complete graph evaluation.
Geometry sampling itself and native callback parity remain outside the Lean evaluator;
the following pure functions model coordinate conversion for sampled values.

`Affine3Q`, `Mat3Q`, `Vec3Q` and `transformSpace3Q` formalize the affine path
for model, object, world and view spaces over exact rationals. Points include
translation, directions omit it, and normals use the transpose of the appropriate
inverse transform. Kernel-checked cases cover translated/nonuniform object-world
transforms, a model-world identity context, the normal covector step, and a complete
graph evaluation where a `Pobject` default converts a supplied world position into
object space. `transformSpace3QChecked` validates each forward/inverse affine pair on the origin
and coordinate basis points before conversion. Normalization is modeled for rational magnitudes,
with zero preserved and irrational magnitudes left undefined in the exact evaluator. LightRT now implements model-space transforms over renderer-supplied matrices, and its parsed
`defaultgeomprop` path accepts model-space declarations and nonnegative texcoord indices can be
sampled through an indexed callback. Other arbitrary custom-primvar callback types, binary32
parity, and GPU parity remain open.
