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
| `versionCompatible`, `parseNodeVersion` | `VersionCompatible`, `ParseNodeVersion` | `MTLX_RESOLVE` vectors |
| `resolveStrict`, `resolveRef`, `resolveRough`, `lookupKeys`, `findNamed` | `MtlxLibrary::ResolveStrict`, `ResolveReference`, `ResolveRough`, `Candidates`, `FindNamed` | `MTLX_RESOLVE` vectors (17 rows); dump |
| — (typed nodegraph validation) | LightUSD `ResolveMtlxGraph`, `ResolveMtlxGraphs`, `MtlxDocument::ResolveNodeGraphs` | `MTLX_GRAPH_RESOLVE`: nodedef category/output/input signature checks, scoped namespace lookup, interface and sibling-graph binding, dependency order, and node/cross-nodegraph cycle rejection (11 cases, including external-library resolution and implementation-linked interfaces) |
| `evalNode_sem_congruent`, `Denotes_sem_congruent` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | A pointwise-equivalent node implementation preserves every evaluated output and its denotation; this is a congruence lemma for future graph inlining proofs |
| `allSome_at_common_fuel`, `evalNode_callSite_rewrite_denotes_forward`, `evalNode_callSite_rewrite_denotes_reverse`, `Denotes_flattenCall_caller_equiv` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | Caller denotations are equivalent across call-site rewriting for closed caller dependencies and a bidirectional call-output denotation contract; a finite-input helper reconciles different depths. `Test.GraphFlatten` proves a concrete one-level depth shift in both directions |
| `flattenCallSources`, `bindIfaceSourceGraph`, `graphCallSourceMap`, `evalNode_sourceBind_denotes_forward`, `evalNode_sourceBind_denotes_reverse`, `Denotes_inlineIfaceSources_into_congruent` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | The alternate flattening transform preserves mapped call inputs as literal, interface, or node-port sources. Forward and reverse body simulations preserve denotation when copied sources match body-interface values; a connected-node regression checks the source remains connected |
| `GOutput`, `evalSource`, `evalGraphOutput`, `graphCallSem`, `graphCallSemWithInputs`, `Denotes_graphCallSem_call_iff`, `Denotes_graphCallSemWithInputs_call_iff`, `Denotes_graphCall_flattenCallSources_output_iff`, `Denotes_flattenCallSources_caller_equiv` (`MtlxSpec/Graph.lean`) | — (Lean graph semantics) | Named graph outputs resolve literals, interface values, or node ports; the source-preserving flatten theorem connects evaluated call inputs to copied body interfaces and proves named output denotation at the copied body port. Caller-node equivalence follows from a bidirectional call-output contract, preserved lookups and closed caller dependencies. `Test.GraphFlatten` checks `out -> pass.out`, a caller node-port input feeding the body interface, and the flattened output |
| `dumpDoc` | `DumpMtlxDocument` | `MTLX_DUMP` vectors (3 documents); dump over 252 corpus files |
| `evalNode`, `Denotes.unique`, `denotes_total` | LightRT `eval_node` / `eval_input` (memoised demand evaluation) | proofs; `mtlxspec-test`; every multi-node `MTLX_EVAL` vector |

## Node evaluation: Lean ↔ LightRT

`MTLX_EVAL` vectors (`tests/generated/lean/mtlx-eval.inc`, 1,140 exact rows, and `mtlx-eval-approx.inc`, 130 approximate rows (tolerance 1e-4)) are replayed by LightRT's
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
| `srgbTextureToLinear`, `linearToSrgbTexture`, `sampleClosest1D`, `sampleLinear1D`, `sampleCubic1D`, `sampleImage2D`, `sampleImage2DGrad`, `textureFootprintOffsets`, `TextureMipRounding`, `textureMipHalf`, `textureMipLevelSize`, `textureMipLevels`, `textureMipMapLevelCount`, `tiledImageCoordinates`, `catmullRomWeight`, `addressTexelIndex` (`MtlxSpec/Texture.lean`) | `srgb_to_linear_f`, `linear_to_srgb_f` in LightRT `color.c`; `texcache_sample_nearest_address`, `texcache_sample_address`, `texcache_sample_cubic_address`, `texcache_sample_address_grad_filter` in `texture.c`; `eval_image` tiled-coordinate transform and filter dispatch in `mtlx_eval.c` | Lean proves decode branch equations, endpoints and normalized-input range, plus encode branch equations, black/white endpoints and the [0,1] input clamp. `Test.Main` checks exact-rational sub-texel dispatch, 4×4 wide-footprint averaging, and round-down/up mip dimensions and counts; LightRT `make test-texture` and LightUSD `tool-lusdrender-texture-sampling` check the derivative sampling behavior. They also cover both decode/encode branches, clamping, 128/255 decode, UV orientation, tiledimage transform, zero-size fallback, and closest/linear/Catmull–Rom sampling. Mip rounding and count are modeled without claiming a MaterialX-mandated policy or native mip selection. The chosen cubic kernel is an implementation policy because the spec does not define one; the derivative model describes bounded supersampling. |
| `worley2Squared`/`worley3Squared`, `worley2Solid`/`worley3Solid`, `cell2Vec3`/`cell3Vec3` | `mx_worley_noise_float` / `_vec2` / `_vec3` in reference `mx_noise.glsl` | 10 approximate 2D/3D Distance and Solid-style Worley vectors (1e-4 tolerance) |
| `OpsReal` (`power`, `sqrt`, `exp`, `ln`, trig, `atan2`, vector normalize/magnitude/distance, `rotate2d`, `range`, `reflect`, `refract`, `place2d`, `trianglewave`, HSV, ramps/splits, circle, line) | LightRT `mtlx_eval.c` | 98 non-unified approximate `MTLX_EVAL_APPROX` vectors (1e-4 tolerance) |
| `stdNode` against `stdlib_ng.mtlx` | — (reference data, evaluated in Lean) | `nodegraph_formulas`: 178 agree, 16 `switch` differences allowlisted (LEAN-203) |
| `checkerboardFactorQ`, `checkerboardR` (`MtlxSpec/Ops.lean`) | `OP_CHECKERBOARD` in LightRT and LightUSD vendored `mtlx_eval.c`; `ND_checkerboard_color3` constant folder | Four exact and four approximate cases check even/odd cells, fractional offset subtraction, and negative-coordinate floor/modulo behavior. Native vectors exposed and now cover the previous parity and offset-sign differences. |
| OpenPBR mixture and coat estimates (`MtlxSpec/OpenPBR.lean`) | `NG_open_pbr_surface_surfaceshader` in vendored and current MaterialX `open_pbr_surface.mtlx` | Lean mix-tree evaluation proves diffuse/subsurface/transmission coefficients equal their closed forms; coat F0/Kcoat and per-channel Emetal/Edielectric/Ebase/base-darkening/coat-attenuation formulas have unit-range proofs; 10 exact example-material vectors; structure and drift gates pass; full responses and native parity remain open |
| `uniformEdf`, Beer–Lambert, extinction, single-scattering albedo, volume source, Henyey–Greenstein, light emission, `ggxD`, `ggxG2` (height-correlated Smith), Schlick/generalized Schlick, dielectric and conductor Fresnel, qualitative/EON Oren–Nayar, `burleyDiffuseFd90_bounds`, `burleyDiffuseFactor_bounds`, `burleyDiffuseBrdf_nonneg`, sheen, `mixBsdf`, `layerBsdf` (`MtlxSpec/Bsdf.lean`) | No native parity mapping yet; LightRT `bsdf.c` uses a simplified OpenPBR-style model | Lean proofs for EDF/VDF identities, albedo bounds and volume-source positivity, GGX distribution nonnegativity, evenness under either tangent-slope sign reversal, and G2 symmetry/nonnegativity; Schlick endpoints/dip and bounds between endpoint reflectances on the unit cosine range; Oren–Nayar A/B coefficient ranges; mix endpoints/complement symmetry/response positivity, layer associativity/positivity and total internal reflection, EON zero-roughness endpoints, Burley diffuse normal-incidence Lambertian limit and factor bounds/nonnegative BRDF for physical unit-range inputs, and sheen-distribution nonnegativity for positive roughness and valid half-angle cosine; native PBS vector replay remains open |

LightUSD's constant folder (`src/tydra/render-converter-mtlx-eval.cc`) replays all 130
approximate evaluation vectors, including 2D/3D Worley Distance and Solid styles. LightRT replays
all 130 approximate vectors, including checkerboard and all 28 unified-noise cases.
