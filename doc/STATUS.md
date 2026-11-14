# Status

Focused update (2026-11-14): generated stdlib nodedefs retain `defaultgeomprop`; all 703 definitions and 145 active geometry-property defaults match the vendored source. Lean metadata proofs, six focused conformance gates and the LightRT vector replay pass. LightRT now binds standard geometry defaults and evaluates object/world geometry nodes when the renderer supplies transforms; its context supports one UV/tangent set and rejects unsupported default overrides. The Lean evaluator binds typed geometry-property defaults from an explicit per-point environment; coordinate-space sampling and native callback parity remain open. Native document flattening materializes geometry nodes using document definitions or nine generated standard-library definitions, with document overrides taking precedence. Native lookup also accepts external-library geometry definitions, with document, external and standard precedence; namespace-aware geometry-definition selection and general geometry-property evaluation remain open.

Texture update (2026-11-14): LightRT and LightUSD now honor literal image coordinates, give those literals zero screen-space footprint, and pass tiled-image derivatives to UDIM sampling. Focused texture, evaluator, UDIM, surface and volume regressions pass. Connected coordinate graphs and varying tiled-image controls now use finite-difference footprints for UV, position and view inputs. The method uses per-image scratch memory, point-samples nested textures, and lacks normal, tangent and arbitrary geomprop derivatives; general derivative parity remains open.

Snapshot: 2026-11-14.

| Phase | Scope | State |
| --- | --- | --- |
| 1 | Document format, values, XInclude, node definitions, graph structure | broad corpus and resolver checks pass; graph flattening is proved for single, repeated/multiple (`tryFlattenCalls_sequence`, `tryFlattenCalls_preserves_drop`) and nested calls (`flatten_nested_preserves`, via `FlattenedBody`), with structural premises (freshness, rank, closure, input totality) discharged by the checked procedure; the semantic contracts are reduced to two named obligations: typing of the implementation body's declared outputs (`graphCallSemWithInputs_sound`) and definedness of those outputs on typed call arguments plus standard-library progress (`graphCallSemWithInputs_progress_of_body_defined`; the library side is proved by `GraphResolvedTyping`/`GraphFloatBinary`); for bodies inside the float-binary subset that pass the executable checks, definedness is proved outright (`graphCall_body_defined_of_checks`), so no semantic assumption remains there; bodies using partial operations outside that subset still need the premise |
| 2a | Standard operator nodes that stay within the rationals | complete |
| 2b | Real-valued standard nodes and PBS equations | complete (native lobe responses are replayed by the `lightrt_bsdf_response`, `specular_*_reference`, `conductor_*` gates, all passing); hemispherical energy is proved exactly for the Lambertian lobe (`lambert_hemispherical_albedo`, `Energy.lean`: directional albedo of ρ/π is ρ) and for convex mixes of such lobes; microfacet/EON/sheen lobe energy stays numeric (white-furnace gates); was: scalar/vector nodes through range, reflect/refract, place2d, trianglewave, ramps/splits, circle, line and graph-derived hexagon are replayed; selected pbrlib formulas and invariants (GGX distribution, Smith G2, Schlick endpoints/dip, dielectric and conductor Fresnel, qualitative and EON Oren–Nayar, Burley diffuse normal-incidence limit and physical-domain response bounds, sheen distribution nonnegativity over physical inputs, layer/mix identities and positivity preservation) plus uniform EDF, Beer–Lambert absorption, extinction, single-scattering-albedo bounds, volume emission source and nonsingular Henyey–Greenstein VDF are modeled and proved; OpenPBR 1.1.2 nested mix expressions are evaluated as lobe coefficients and proved equal to the closed-form diffuse, subsurface, and transmission weights; coat F0/Kcoat, per-channel metal/dielectric/base albedo estimates, base darkening and coat attenuation are modeled with unit-range proofs; CTest checks the mix, coat formula and layer structure in both vendored and current MaterialX graphs; ten OpenPBR examples have exact drift-checked lobe-weight and coat-formula vectors; the OpenPBR lobe-response composition (`OpenPbrResponse`: dielectric base, specular layer, metal mix, sheen and coat layers) is proved to preserve the pointwise response+transmittance budget and nonnegativity given budgeted lobes and unit weights, with limiting cases (no coat/sheen, full/zero metalness, pure diffuse); individual-lobe hemispherical energy bounds remain numeric-only (white-furnace); native LightRT/LightUSD lobe parity and further pbrlib vectors remain |
| 3 | Validation rendering | complete (2026-11-14 re-run: all 62 default MaterialXView cases pass inside the 37/37 ctest); OpenPBR pearl and Standard Surface jade now pass (subsurface matched to the reference's tinted-diffuse treatment; issue lightrt/05 resolved; 64 cases); GPU parity appears under "Not attempted" and OSL `testrender` parity is gated by `osl_image_comparison`; was: partial; deterministic CPU path tracing, analytic emission/Lambert checks, node and lobe AOVs, and white-furnace coverage are implemented; the 63-case MaterialXView image gate passes in the current build, including official OpenPBR, Standard Surface and USD Preview examples; broader material coverage, OSL image comparisons, and full lobe-response parity remain |
| 4 | Textures and procedural noise | modeled and replayed as listed below; the only unattempted items are those under "Not attempted"; was: exact-rational address-mode maps (with bounds and clamp idempotence proofs), closest/linear/Catmull–Rom axis kernels, 2D image sampling with lower-left UV origin and constant-default handling, bounded derivative-aware 4×4 footprint filtering, exact round-down/up box-filtered mip generation and trilinear LOD selection, with dimension/count positivity proofs, the `tiledimage` transform from its reference graph, and `checkerboard`, `grid` and `crosshatch` modulo/shape semantics from their reference graphs; sRGB ↔ linear Rec.709 channel transfer is modeled over the reals with branch/endpoint proofs, decode nonnegativity and unit-range bounds, and encode input clamping; exact decimal-rational cmlib matrices model ACEScg, linear AdobeRGB, linear Display P3, linear ACES2065-1 (AP0), linear Rec.2020, and XYZ D65 to linear Rec.709; real-valued cmlib curves model gamma 1.8/2.2/2.4 Rec.709 and gamma-2.2 AP1 / gamma-563/256 AdobeRGB matrix compositions; color4 alpha is preserved; 2D/3D Worley Distance and Solid styles are modeled; the spec names `cubic` but does not specify a reconstruction kernel (`LEAN-501`); LightRT selects Catmull–Rom and dispatches closest/linear/cubic through image, latlong, triplanar and tiled-image evaluators; native tests pass for top/bottom UV rows, tiledimage transform, zero-size fallback, bilinear/cubic reconstruction, constant/periodic/clamp/mirror addressing, out-of-range default, both sRGB transfer directions and threshold branches, linear-space mip generation and derivative-based LOD; cmlib ACEScg/AdobeRGB matrices and gamma-before-matrix outputs, plus linear Display P3/AP0/Rec.2020/XYZ D65 matrices, through LightRT's MaterialX evaluator; LightUSD's built-in ColorTransform also matches cmlib AP0, Display P3, Rec.2020, AdobeRGB and XYZ D65 matrices to linear Rec.709, plus Rec.709 gamma-1.8/2.2/2.4 and encoded AP1 gamma-2.2 / AdobeRGB gamma-563/256 transforms for positive RGB samples; its MaterialX cache also supports opt-in round-up linear-RGBA mips with derivative-selected trilinear image sampling; checkerboard parity/offset, grid negative-UV/stagger, and crosshatch diagonal/negative-UV/stagger vectors replay in both native evaluators; the hexagon signed-distance shape and its center/radius vectors replay in both; four approximate Solid vectors replay in LightRT and LightUSD; unified-noise semantics model default jitter and exact rational half-turn/full-turn rotations, plus real-valued 2D/3D Worley Distance at arbitrary feature jitter; 86 unified-noise vectors replay in both native evaluators, including eight default-jitter rows, sixty selected non-default cases, and eighteen boundary probes at jitter 0 and 2; 2D half-turns plus selected binary32 2D/3D rotations at jitter 1.12345, 1.25, 0.7345, 1.07123, 0.314159 and 1.61803 are covered, along with 2D/3D Perlin, Cell, Fractal, Worley Distance and Worley Solid at four added non-special jitters; proof for arbitrary float jitter angles, exhaustive jitter coverage, mip integration into LightUSD shared Tydra decoding, broader color-space conversions and cross-renderer cubic kernel parity remain open |

Nothing below makes a claim about a phase that has not started.

**Latest integrated run: 37 of 37 CTest tests pass, including the optional
MaterialXView comparison, with `-DMTLXSPEC_REQUIRE_FULL_SUITE=ON`; no
conformance tests skipped. The 63 MaterialXView cases all pass, including 15 official examples across OpenPBR, Standard Surface and USD Preview.
This does not imply all planned conformance coverage is complete.**

## 1. Test suite

| Test | What it checks | Result |
| --- | --- | --- |
| `lean_build` | The model and every proof compile | pass |
| `lean_test` | Runtime checks of the computable definitions | pass |
| `lean_vectors_check` | Generated vectors match the committed files | pass, 6 files, no drift |
| `lean_axioms` | No `sorry`, project axiom or `native_decide` in any theorem | pass; only `propext`, `Classical.choice`, `Quot.sound` |
| `spec_citations` | Quoted specification text is at the cited lines | pass, 25 rows |
| `issue_tags` | Registry rows and `SPEC-ISSUE` tags are in bijection | pass, 25 tags |
| `spec_provenance` | Vendored specification files match their hashes | pass |
| `native_vector_copy` | LightUSD compiles the canonical vector bytes | pass |
| `native_lean_vectors` | LightUSD replays the document vectors | pass, 208 checks |
| `lightusd_schema_tests` | LightUSD schema and color-transform tests | pass, 13/13 |
| `lightusd_mtlx_mip_tests` | Opt-in mip preload and derivative-selected sampling through the MaterialX image evaluator | pass |
| `lightrt_vector_copy` | LightRT compiles the canonical vector bytes | pass |
| `lightrt_lean_vectors` | LightRT replays the node evaluation vectors | pass: 1,139 exact + 210 approximate comparisons; 56 exact rows have no modeled expected value |
| `lightrt_bsdf_response` | LightRT evaluates the Lean-generated isotropic GGX response fixtures | pass, 5 vectors |
| `lightrt_texture` | LightRT texture sampling and mip-pyramid regression | pass |
| `lightrt_node_truth` | LightRT's own per-node test | pass, 67 of 67 |
| `nodegraph_formulas` | Reference nodegraph definitions evaluated against the node formulas | pass: 196 agree, 16 allowlisted |
| `openpbr_structure` | Vendored OpenPBR 1.1.2 mixture, coat formula, and layer wiring | pass |
| `openpbr_source_structure` | Current MaterialX OpenPBR 1.1.2 mixture, coat formula, and layer wiring | pass |
| `openpbr_vectors` | Exact OpenPBR lobe weights and per-channel coat formula outputs | pass, 10 vectors, no drift |
| `dump_diff_libraries` | Three-way dump comparison, vendored libraries | pass, 11 files |
| `dump_diff_fixtures` | Three-way dump comparison, include/namespace/token fixtures | pass, 4 files |
| `dump_diff_corpus` | Three-way dump comparison, MaterialX libraries, TestSuite and Examples | pass, 252 files |

Two negative controls were run by hand and are not part of the suite: a tampered LightUSD dump
makes `run-dump-diff.py` fail, and a planted `sorry` makes the axiom audit fail. The LightRT
vector test failed on 109 of 1,004 vectors before the fixes of section 3, which shows it
discriminates.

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

## 3. Node evaluation (Phase 2a)

The model defines 64 standard node categories directly as functions on exact rational channels
(`MtlxSpec/Ops.lean`): arithmetic and rounding, `clamp`/`min`/`max`, `mix`, `remap`,
`smoothstep`, `contrast`, `luminance`, `saturate`, the blend and merge compositing nodes,
`premult`/`unpremult`, the conditionals, `switch`, `extract`, `convert`, `combine`,
`separate`, the boolean nodes, and matrix `multiply`/`transpose`/`determinant`.

Two independent checks:

| Check | Against | Result |
| --- | --- | --- |
| 1,195 exact rows plus 210 approximate vectors | LightRT `mtlx_eval.c` through its real XML reader and document builder | 1,139 exact and 210 approximate comparisons pass; 56 exact rows have no modeled expected value |
| 212 nodegraph evaluations (105 reference definitions × 2 inputs, plus crosshatch and one line case) | the reference library's own `stdlib_ng.mtlx`, evaluated with the model's graph semantics | 196 agree; 16 differ, all `switch` (LEAN-203) |

A further three nodegraph evaluations have no graph value because their graphs use operations the
model does not define. Another 164 evaluations have no modeled direct formula, including 16
surface-shader conversion cases; these are not counted as graph comparisons.

The nodegraph-formula comparison does not execute generated reference shaders: it compares
the model with shipped graph data, and primitive-node agreement also relies on the reference
GLSL sources. Separate controlled image comparisons execute MaterialXView GLSL and generated
OSL; their coverage and limitations are documented in the dated validation notes.

The original 109 LightRT disagreements came from 12 defects (IMPL-001 to IMPL-012 in the registry), all
fixed on LightRT branch `mtlx-conformance` and re-vendored into LightUSD. The most consequential:
`dot` evaluated as `dotproduct`; `plus`/`minus` ignoring `fg`/`bg`/`mix`; matrix
`multiply` done component-wise; and omitted inputs taking hard-coded defaults that differed from
the nodedef. LightRT now applies real nodedef defaults at load from a table generated by the Lean
model.

One LightRT behaviour was kept deliberately: an unauthored `lumacoeffs` uses the Rec.709
coefficients of the renderer's working space rather than the nodedef's ACEScg default, which the
specification permits (LEAN-303).

### Procedural noise (part of Phase 4)

`MtlxSpec/Noise.lean` transcribes the reference `mx_noise.glsl` exactly: the lookup3 hash over
`UInt32`, and Perlin, fractal and cell noise over the rationals. 99 vectors at dyadic coordinates
(so the lattice cell and fractional part are exact in binary32) cover `noise2d`, `noise3d`,
`fractal2d`, `fractal3d` and `cellnoise2d`/`cellnoise3d` in float and three-channel form.

LightRT's independent C port agrees on all of them after one fix (IMPL-013, multi-channel
`fractal3d`); 4 of the 99 disagreed before. The two transcriptions were written separately, so
agreement on the hash-driven values is evidence that both follow the reference source; it is not
a comparison against the reference running. Worley Distance and Solid styles are modeled for 2D and 3D; six Distance and four Solid vectors replay in LightRT and the LightUSD constant folder. Unified noise models default jitter and exact rational half-turn/full-turn rotations; the real-valued Worley Distance branch uses unrotated position and supports arbitrary feature jitter. Twenty-four unified-noise vectors replay in both native evaluators, including selected non-exact 2D/3D binary32 rotations at jitter 1.12345, the 2D Fractal angle at jitter 1.25, and two 2D/3D Distance cases at jitter 1.25. The selected Float32 generator path shares host `cosf`/`sinf`/`sqrtf` operations; arbitrary jitter-angle proofs remain open.

### Texture derivative filtering (part of Phase 4)

`sampleImage2DGrad` formalizes LightRT's current CPU policy over exact rationals: it uses the selected point filter while both UV derivative spans cover at most one texel, and otherwise averages the selected filter at the centers of a fixed 4×4 grid. The model preserves the lower-left UV convention, independent address modes and constant-mode rejection of an out-of-range center. This is bounded footprint supersampling, not mipmap selection. The native regression checks both the sub-texel dispatch and the wide-footprint average on a two-color image in LightRT and LightUSD. LightRT now offers opt-in round-up mip generation and trilinear LOD sampling selected from UV gradients; this policy does not replace the existing default supersampling path, and LightUSD mip integration remains open.

## 4. What the Lean model covers

6350 lines in 14 modules, 235 theorem/lemma declarations. See `verif/lean/README.md` for the
current results and remaining premises. Value-bound
`flattenCall` has body-output and caller-output preservation theorems. For `flattenCallSources`,
forward and reverse body simulations prove denotation equivalence under a source-denotation
correspondence, and `Denotes_graphCall_flattenCallSources_output_iff` connects that simulation to
named graph-call outputs. `Denotes_flattenCallSources_caller_equiv` proves declared caller-node
equivalence given a bidirectional call-output contract and closed dependencies; retained caller
lookup preservation now follows from the transformation. Interface-source correspondence follows
from preservation of caller node-port inputs, derived by a fuel-by-fuel simulation of a closed
upstream region. Caller-region and body lookups now follow from declaration, closure and namespace
conditions. Deriving those structural conditions and the full call-output contract from general
graph well-formedness remains open. A source-level theorem now covers every declared output kind
(node port, literal or interface), and undeclared outputs are undefined. Routing different caller
ports to different flattened sources is now supported by `flattenCallPorts`. Downstream caller
equivalence for a single call is proved under explicit freshness, closure, successful-input and
non-call-operation assumptions. Automatically deriving those assumptions and handling arbitrary
nested or multiple calls remain open.

Multi/nested-call flattening (2026-11-14): `GraphNested.lean` iterates the checked single-call step (`tryFlattenCalls`) into a `VerifiedPortFlattenSequence`, drops the wrapper once no call remains, and shows a body flattened first (nested calls) may replace the original body in the caller's call semantics. `OpenPbrResponse.lean` composes lobe responses along the OpenPBR graph and proves the budget/nonnegativity guarantees above.

Total, sound standard semantics and premise-free call progress (2026-11-14): the model's `stdSem`
is total and output-sound on every declared output. A result of the declared type is kept; an
undefined or wrongly typed result becomes the declared output type's default (`Ty.defaultVal`);
the implemented partial evaluator is kept as `stdSemPartial`. `stdSem_sound` (unconditional),
`stdSem_progress` (typed progress on every graph, given no custom output types) and
`stdSem_of_partial` (correctly typed defined results unchanged) hold; `stdSem` equals the generic
`totalizeSem` of `stdSemPartial` (`stdSem_eq_totalizeSem`). `graphCallSemWithInputs_progress`
(`GraphNested.lean`, over `totalizeSem`) and its instance `graphCallSemWithInputs_progress_stdSem`
(`GraphTotal.lean`) need only the decidable body checks (input/output typing, coverage, rank
discovery under every typed call-argument interface) and `SigDefaultable`: no body-definedness and
no output-soundness hypothesis remains. The premise-carrying form is
`graphCallSemWithInputs_progress_of_body_defined`. The vector generator, corpus/direct-graph
checkers and `evalInGraph*` observe `stdSemPartial`, so recorded vectors and corpus tallies are
unchanged; tests asserting undefined results (`GraphRadical`, inherited add soundness) likewise use
`stdSemPartial`; `stdSem_total_on_malformed` covers the new behaviour. Native evaluators already
return the defined result wherever the model does, so every replayed vector is unchanged; the
default is a model convention for undefined cases, not a renderer behaviour claim.

LightUSD colorspace-aware mips: an image node with an explicit transfer override now samples a
derived sRGB-encoded texture (`MaterialXBuildTransferOverrideTexture`, one per source and
correction, capped at 64 MiB, oversize/non-RGBA8/UDIM/Ptex keep the per-sample fallback), so the
shared mip generator and hardware samplers filter in the override's space on CPU, GL, Vulkan and
CUDA/HIP. Checked on the CPU reference (`lusdview_lightrt_bridge_test`); not run on a GPU. Offline compile of the current sources (2026-11-14): glslc (vulkan1.2) accepts `mesh.frag`, `raytrace.comp`, `raytrace_swbvh.comp`; the concatenated kernel source compiles with `nvcc -arch=compute_80 --use_fast_math` (PTX) and `hipcc --offload-arch=gfx1201 -ffast-math` (code object), the same compiler frontends NVRTC/HIPRTC use. The NVRTC API (`--gpu-architecture=compute_80 --use_fast_math`) and the HIPRTC API (`--offload-arch=gfx1201 -ffast-math`) also return success on the same source (run after the last source change).

Output soundness of the implemented evaluator and energy/legacy coverage (2026-11-14):
`StdSound.lean` proves `stdNode`/`noiseNode` results are typed by the node's output type (the
`separate2/3/4` nodes return scalar floats), and `stdSemPartial_sound` turns that into output
soundness for any library whose `separate` definitions declare float ports (`SepFloat`); hence
`stdSem_eq_partial`: the totalization changes no result the evaluator defines. `SepFloat` holds on
the 1,480 nodedefs of the vendored and current MaterialX libraries (`std_sem_sep_float`,
`std_sem_sep_float_current`). `Energy.lean` adds `lightRtGgxD_normalized`
(`2π ∫₀¹ D(μ) μ dμ = 1` for every positive alpha, exact), alongside the Lambertian albedo.
`lightRtGgxSpecular_albedo_normal_le_one` bounds the GGX specular lobe's directional albedo at normal incidence by 1 for `f0, f90 ∈ [0, 1]` (height-correlated Smith visibility and Schlick Fresnel are each in `[0, 1]`, and the half-angle substitution reduces it to the normalization). The bound for general view directions needs the Smith `G1` visible-normal identity and is not proved; EON and sheen energy remain numeric-only.
Legacy documents: `upgrade_diff_legacy` now compares LightUSD with the reference upgrade on the five
TestSuite fixtures plus every current document re-labelled as 1.22, 1.25, 1.36, 1.37 and 1.38
(about 1,700 comparisons). It found three divergences in LightUSD, now fixed with regression
coverage: nodes sharing a bound interface name are renamed (`mix` to `mix2`) in the 1.37 to 1.38
step, filename-typed elements gain an empty value and `%UDIM`/`%UVTILE` are rewritten in the 1.35 to
1.36 step, and `type="matrix"`/`"vector"` and `default` become `matrix44`/`vector3`/`value`. See
`issues/lightusd/02-legacy-upgrade-divergences.md`. Starting versions 1.23, 1.24, 1.26, 1.34 and 1.35 were not upgraded at all before. LightUSD now ports the reference's legacy ladder step by step (see `issues/lightusd/03-legacy-shader-upgrade-fidelity.md`), and eight authored fixtures (`assign`, constant `color`, `graphname`, `opgraph`, `matrix`/`default`, `geomname`/`override`/`materialinherit`, `geomattr`/udim sets/bindparam, nodedef `type` to output) are identical to the reference together with the five TestSuite fixtures and about 1,700 relabelled corpus documents; `tests/upgrade-diff-allowlist.txt` is empty.

Lean items closed or narrowed (2026-11-14): (3) custom (typedef'd) types now have an opaque-text
value model (`Val.str` has any custom type; default `Ty.defaultVal (.custom _) = .str []`), so
`SigDefaultable` holds for every signature (`sigDefaultable_all`) and the progress theorems
(`graphCallSemWithInputs_progress`, `_progress_stdSem`, `stdSem_progress`) no longer assume the absence of
custom output types; `StdSound` was strengthened (`mkVal_notStr`) to keep `stdSemPartial_sound`. (2)
`NoiseRotation.lean` models the unified-noise rotation over the reals for every jitter: 2D rotation
and 3D Rodrigues rotation about the normalised axis `(0.1, 1, 0)`; norm preservation, composition,
period `1/250`, the exact special cases (jitter 1, 251/250, 501/500, 5/4) including the rational
3D half-turn matrix of `unifiedRotateExact`; and error bounds for any implementation: angle pipeline
(`unifiedAngle_pipeline_error`, which shows the `90000` amplification of the jitter rounding),
`rot2_error` and `rod3_error` in terms of angle, cosine/sine and product errors. Bit-exact binary32
behaviour is not modeled; the bounds take the implementation's rounding errors as parameters. (1)
`EnergyDisc.lean` proves `ggxAlbedoDisc_le_one` **unconditionally**: for every outgoing direction
`wo = (s, 0, c)` above the surface, any roughness `α > 0` and Fresnel endpoints in `[0, 1]`, the
directional albedo `∫_{x²+y²<1} f(wi, wo) dx dy` of LightRT's isotropic GGX specular lobe is at most 1.
The incident direction is parametrised by its projection on the unit disc, so `f cos θi dω_i` is
`f dx dy` (isotropy makes the azimuth of `wo` immaterial). The proof bounds `f` by `D G1 / (4 c w)`
(`lobeDisc_le`, using `G2 ≤ G1`), changes variables on the open disc to the slope plane of the half
vector, `q = ((x + s)/(w + c), y/(w + c))` (`qmap`; derivative `fq`, Jacobian
`(1 + s x + c w)/(w (w + c)³)` in `det_fq`, injective by `qinv_qmap`, and `weight_identity`
`D(n·h)/w = 4 |det Dq| P22(|q|)(c + s q₁)`), and evaluates the slope-plane integral exactly
(`lintegral_slope_plane`: `∫ P22(|q|)(c + s q₁)⁺ dq = (c + sqrt(α² + (1-α²)c²))/2`, the Smith
visible-normal identity). Both sphere facts that the earlier abstract-measure theorem
`EnergyGeneral.ggxAlbedo_le_one` assumed are thereby established for this concrete
parametrisation; that theorem is kept for reference. `scripts/check-ggx-albedo.py` still checks the
bound and the two facts numerically. Sheen energy is not provable (LEAN-701); EON is proved in `EnergyEON*.lean`.

Isotropy and binary32 (2026-11-14): `EnergyIsotropy.lean` proves `ggxAlbedoDiscG_le_one`: the GGX
albedo bound for any outgoing direction `wo = (a, b, c)` (the disc is rotated by the matrix taking
`(a, b)` to `(s, 0)`, which preserves the disc, the height and Lebesgue measure; `lintegral_lobeDiscG`),
so the azimuth of `wo` is no longer assumed. `Binary32Rounding.lean` defines a real-valued binary32
rounding `fl32` (24-bit significand, unbounded exponent range) with `fl32_error`
(`|fl32 x - x| ≤ 2⁻²⁴|x|`) and models the 2D `unifiedRotate2dBinary32` pipeline step by step:
`unifiedAngle_binary32_error` bounds the computed angle by `angleErrBound J` (below `1/400` rad for
`|j| ≤ 2`) and `rot2_binary32_error` bounds each rotated coordinate by
`(|x| + |y|)(angleErrBound J + εf) + 5u(1 + εf)(|x| + |y|)` for every jitter and point, with `εf` the
accuracy of `cosf`/`sinf` (not correctly rounded, so a parameter). The 3D pipeline reuses the same
angle bound with `rod3_error`; its product/sum roundings are not instantiated. Overflow and
subnormals are outside the model.

## Not attempted: requires hardware or tools this host lacks

- GPU runtime parity on real devices: requires a Vulkan/CUDA/HIP device; not attempted. Shaders and
  kernels are verified by offline compilation only (glslc, NVRTC compute_80, HIPRTC gfx1201).

OSL `testrender` image comparison is now reproducible here: `scripts/setup-osl.sh` builds OSL, its
`testrender` and the MaterialX OSL driver, and the opt-in `osl_image_comparison` ctest gates LightRT
against it (see `doc/validation/osl-comparison.md`; all four official examples pass the gate, the
rough-transmission probe at RMSE 0.152 does not and is unexplained).

## 5. Findings registry

22 specification entries (`verif/lean/ISSUES.md`): 10 reproduced by running the reference
library, 4 derived from its shipped sources and data, 2 candidates read off its GLSL, 6 notes.
Twelve are places where the reference contradicts the specification text; nine are places where
the text does not determine the behaviour. A second table lists the 18 implementation defects.

Evidence from the shipped data library: under the strict reading, 9 node instances in
`stdlib_ng.mtlx` match more than one signature (LEAN-101); all 2,036 typed values in
`stdlib_defs.mtlx` and all 3,657 element names satisfy the strict grammars; 16 `switch`
nodegraph definitions do not clamp (LEAN-203).

## 6. Implementation changes

- **LightUSD**, branch `mtlx-conformance` (off `core-refactor`): new
  `src/core/mtlx-resolve.{hh,cc}`, `tests/core/test_mtlx_lean_vectors.cc`,
  `tests/core/lmtlxinfo.cc`; vendored `src/external/lightrt/mtlxrender` re-synced. The existing
  `MtlxDocument` loader and its consumers do not yet use the new resolver. After the re-sync,
  82 MaterialX and lusdrender ctests pass (6 skipped for missing devices or assets, as before).
  The Tydra constant folder replays all 263 canonical approximate vectors, including unified-noise cases at default and non-default jitter, grid/crosshatch negative-UV cases, and hexagon center/radius cases; non-default rotation cases use 1e-4 tolerance for binary32 conversion. `./build_ninja/src/test_tydra` is the direct regression command for this vector gate. The optional OpenUSD VDB fixture is skipped unless `LIGHTUSD_OPENUSD_VDB_FIXTURES` points at the upstream fixture directory. The `lusdrender --mtlx` entry point has a focused CPU validation CTest. It resolves nested XIncludes, upgrades and validates the graph, evaluates each sphere hit with world position, normals, UVs and derivatives, and retains UVs for MaterialX image nodes. The CTest checks connected emission and analytic Lambert values, position/image spatial variation, named-node PFM output, lobe-selection weight AOVs, missing-node rejection, and unsupported GPU-path rejection. External MaterialXView/OSL image comparisons remain open; their renderer dependencies are not installed on this host. A new deterministic CPU quadrature CTest covers diffuse, dielectric, metal, subsurface, coat, sheen, no-specular, and colored cases at normal and grazing views. It caught a grazing diffuse+specular energy of 1.163; LightRT now applies Fresnel attenuation to diffuse/subsurface, and the gate passes.
- **LightRT**, branch `mtlx-conformance` (off `formal-lean`, separate worktree): loader and
  evaluator fixes, `tests/lean_vectors.c`, `mtlx_stdlib_defs.inc`, and the BSDF white-furnace
  regression. LightRT `make test-lean` passed 1,324 vectors with 0 failures;
  `make test-white-furnace` passed its deterministic hemisphere integration after the weighted
  Fresnel diffuse-energy fix. Five Lean-generated pointwise response vectors check the isolated isotropic dielectric GGX lobe
  through `bsdf_eval_lobes`; the renderer now uses height-correlated Smith G2, proved equivalent
  to the PBRSpec formula for unit directions above the surface.
  The full CPU renderer was built with local TinyGLTF/TinyEXR
  dependencies; it exposed uninitialized optional `ShadeContext` fields in both integrators.
  After zero-initialization, repeated onyx renders are identical and all 26 regenerated golden
  scenes pass at zero RMSE. LightUSD GPU parity remains unverified on this host.

## Open items

- Prove graph flattening preserves denotation. The Lean `flattenCall` transformation substitutes
  resolved call-site values, removes the graph-call declaration, redirects caller references and
  appends the copied body under a namespace. `Denotes_flattenCall_body` proves implementation
  output preservation in the combined graph. `Denotes_flattenCall_caller_forward` preserves
  successful caller outputs from a denotational call-output contract, even when the copied body
  takes more fuel; its lookup premise covers names declared in the original caller. A concrete
  `Denotes_flattenCall_caller_equiv` proves both directions for declared caller nodes when ordinary
  dependencies resolve in the caller and the call-output contract is bidirectional. The Lean
  graph-call model evaluates call-site input sources and maps their values onto body interfaces.
  `Denotes_graphCall_flattenCall_output_iff` connects the value-bound transform to named body
  outputs. For source-preserving flattening, forward and reverse body simulations account for fuel
  differences from caller node sources, and
  `Denotes_graphCall_flattenCallSources_output_iff` connects the result to a named implementation
  output when each copied interface source matches the value supplied by the evaluated call input.
  `Denotes_flattenCallSources_caller_equiv` then handles declared caller nodes given a bidirectional
  call-output contract, preserved lookups and closed caller dependencies. A regression checks a
  connected caller input and its flattened implementation output.
  `flattenCallSources` now has a source map that rewrites mapped implementation interfaces to the
  caller's original literal, interface, or node-port sources. A regression proves a connected node
  input remains connected and evaluates to the same concrete output as the graph-call denotation.
  Interface-source correspondence now follows from preservation of caller node-port inputs; a
  closed-region theorem derives that preservation at arbitrary depth, without assuming
  acyclicity. Retained caller and namespaced body lookups follow from the transformation and
  explicit declaration, closure, injectivity and freshness conditions. General graph
  well-formedness and full call-output contract derivations remain open.
- `ggxD_evenHx` and `ggxD_evenHy` prove the anisotropic GGX distribution is invariant under
  reversing either tangent slope; the full Lean build, runtime checks, generated-vector drift
  check and axiom audit pass after this addition.
- `schlickBaseR_bounds` proves generalized input-range control for the base Schlick curve:
  with `0 ≤ cosine ≤ 1`, nonnegative exponent and `r0 ≤ r90`, the response lies between the two
  endpoint reflectances.
- `orenNayarAB_bounds` proves the PBRSpec rough-diffuse coefficients stay in `1/2 ≤ A ≤ 1` and
  `0 ≤ B ≤ 0.45` for every real roughness value.
- `evalNode_sem_congruent` and `Denotes_sem_congruent` establish that pointwise-equivalent node
  implementations preserve graph evaluation and denotation. New `evalNode_graph_congruent` and
  `Denotes_graph_congruent` lemmas prove the same when every node-name lookup is preserved across
  the graph rewrite. `evalNode_iface_congruent` and `Denotes_iface_congruent` also prove
  pointwise-equal interface rebinding preserves evaluation and denotation. New
  `evalNode_rename_congruent` and `Denotes_rename_congruent` show that renaming every node and its
  internal node references preserves denotation when each renamed lookup resolves to the matching
  renamed declaration. This supplies the namespacing simulation step, but does not yet prove
  flattening that substitutes implementation interfaces and rewrites caller call sites. Full
  conformance CTest passed 19/19 after these additions (137.91 seconds), including the axiom
  audit and corpus comparisons.
- LightUSD commit `86c2fedc9` routes `MtlxDocument` file parsing, `.mtlx` composition-layer
  loading and Tydra file conversion through `mtlx-resolve` for nested XIncludes. The regression
  checks root → nested library → node library, composition-layer import and rejection of unsafe
  absolute/parent-traversal hrefs. LightUSD commit `ede4e8cbb` also applies defaults from
  embedded nodedefs, including inherited input declarations, in the DOM while preserving authored
  values and connections. LightUSD commits `a8a7080bc` and `1aa850b6f` load the Lean-generated
  MaterialX 1.39.6 stdlib nodedef table, retain all declared signature inputs, and apply supported
  standard defaults by nodedef or category/output signature. Scoped colorspace/fileprefix/
  geomprefix/namespace attributes inherit through the parsed DOM; local values override inherited
  values. LightUSD's explicit `ResolveMtlxGraph`/`ResolveMtlxGraphs` API now resolves nodedef
  category and port signatures, checks connected input and output types plus interface and
  sibling-nodegraph references, returns dependency order, and rejects node and cross-nodegraph
  cycles; eleven focused cases pass in `test_mtlx_lean_vectors`, including scoped namespace lookup,
  external library definitions, implementation-linked graph interfaces, and the opt-in
  `MtlxDocument::ResolveNodeGraphs` path with generated standard nodedefs. An exploratory corpus
  scan parsed 252 documents and validated 249 when all 56 library documents supplied definitions;
  the remaining three are a shipped category/nodedef mismatch, a pre-1.39 graph requiring upgrade,
  and a malformed matrix literal. Parsing and Tydra do not invoke validation automatically.
  Broader namespace resolution in DOM consumers and graph flattening remain open.
- LightRT's full CPU renderer was rebuilt with the local TinyGLTF/TinyEXR dependencies. The
  first golden run exposed uninitialized optional `ShadeContext` fields: texture-bearing renders
  varied across repeated runs. LightRT now zero-initializes the context in both CPU integrators;
  repeated onyx renders are byte-identical and all 26 regenerated golden scenes pass at zero RMSE.
  LightUSD's GPU parity tests still need a machine with the required devices. The viewer graph
  audit fixed vector-width dot, unclamped mix, texcoord-set selection, safe-power zero
  handling, zero-axis rotation, zero-vector normalization, degenerate smoothstep and CPU-compatible modulo in Vulkan shader paths.
  Static parity checks pass, and software-BVH compute plus raster shaders compile locally;
  the ray-query shader and hardware parity remain unverified.
- Continue spec-compatible version upgrades, units and look/assignment elements. LightUSD
  commits `2147f0943`, `5655469f7`, `34ed8e5ff`, `d7bc380db`, `4e8177ffd`, `3fd090260`,
  `ac8487ec3`, `449209f0b`, `5b17c0bf7` and `089097baa` implement 1.36–1.38 migrations, including
  matrix inversion, rotate/compare/transform nodes, combine/separate, `geomattrvalue`, atan2,
  color2 channels, graph bindings, normalmaps, thin-film layers and channel selectors. LightUSD
  commit `1ff76163b` adds 1.22 opgraph/shader conversion and 1.25 shader override migration;
  `71a92ad18` adds native document-upgrade assertions; `5f6308945` parses typed looks and
  materialassign records; `78dfaab81` exposes authored input unit metadata; `ca5859c83` adds
  document-level linear conversion for authored scalar/vector inputs; `1d5207bac` parses geometry
  collections and resolves matching direct look assignments while retaining authored order. The
  `upgrade_diff_legacy`
  compares upgraded LightUSD and MaterialX 1.39.5 dumps for TestSuite
  `syntax_1_22.mtlx`, `syntax_1_25.mtlx`, and `syntax_1_36.mtlx` through
  `syntax_1_38.mtlx`; all five are byte-identical. The 1.22 migration lowers opgraphs, legacy
  parameters, shader graph bindings and shader/material elements; 1.25 migrates shader inputs and
  material overrides. `native_lean_vectors` now passes 216 checks. Full conformance CTest passes
  **24/24** in 135.44 seconds, including the 252-document unupgraded corpus comparison and Lean
  axiom audit. `MtlxDocument::ConvertToUnit` converts valued float/vector2/3/4 node inputs and
  clears their unit annotations; native tests cover centimeter-to-meter scalar/vector values,
  nodegraph-interface and nodedef exclusions, and atomic failure for an unknown target. The
  MaterialX 1.39.5 converter agrees on the scalar/vector results. `GetMaterialAssignmentsForGeometry`
  resolves direct look assignments by literal path or nested named collections, including collection
  exclusions and cycle detection; the MaterialX 1.39.5 collection matcher agrees on the tested paths.
  Typed look/materialassign parsing, unit conversion, and direct assignment resolution are covered.
  Render-scene application, inherited look behavior, and broader pre-1.39 coverage remain open.
  MaterialX TestSuite graph scan passes 145/146; the remaining failure is the malformed matrix
  literal in `vector_math.mtlx`.
- (Historical note, superseded by the phase table above.) Phases 2b, 3 and 4 were incomplete at the time. The OpenPBR model covers nested mix weights for thin-walled subsurface, diffuse/subsurface/transmission selection and metal/dielectric selection, plus graph-derived coat F0/Kcoat and per-channel base/coat attenuation with unit-range proofs. Ten exact example-material vectors now cover both lobe weights and coat formulas. `openpbr_structure` checks the mixture, coat, and layer wiring in both the vendored 1.39 library and current MaterialX source. Complete OpenPBR lobe responses and native parity, renderer validation, remaining pbrlib work, arbitrary-jitter Fractal parity, broad UV/color-space semantics and cross-renderer cubic parity remain open.

### Graph-call denotation with fuel shifts — 2026-11-12

`MtlxSpec.Graph` now contains `allSome_at_common_fuel`, which combines finitely many successful
input denotations at one target fuel, and `evalNode_callSite_rewrite_denotes_forward`, which
translates successful caller evaluations across call-site rewrites using only a denotational
contract for the removed call. `Denotes_flattenCall_caller_forward` specializes that result to the
concrete flattening transformation. Its lookup premise only asks that declarations present in the
caller still select their rewritten caller nodes, allowing the appended implementation body to
introduce fresh names.

`Test.GraphFlatten` constructs a call with a depth-one constant implementation and a two-node
copied body. The original caller output evaluates at fuel 2 while the flattened caller needs fuel
3. Lean proves caller denotation equivalence under a bidirectional call-output contract and
well-formed ordinary dependencies; the executable test checks the depth shift. `GOutput` now
represents a named connection to a literal, interface value, or node port, and
`DenotesGraphOutput_node_iff` connects a named node-port output to the node denotation. The
regression models the implementation output as `out` connected to `impl.out`. This establishes
source-connected output semantics, but the call's output contract is still supplied to the
flattening theorem rather than derived from that graph output; source-connected call-input
substitution also remains open. Full
`ctest --test-dir build -j4 --output-on-failure` passes **19/19** in 117.11 seconds, including the
axiom audit and 252-document comparison. `node pages/build.mjs` and `git diff --check` pass.

## 7. How to reproduce

```sh
scripts/setup-oracle.sh
cmake -S . -B build -DMTLXSPEC_REQUIRE_FULL_SUITE=ON \
  -DLIGHTUSD_ROOT=<LightUSD> -DLIGHTUSD_BUILD_DIR=<LightUSD>/build_ninja \
  -DMATERIALX_ROOT=<MaterialX> -DLIGHTRT_ROOT=<LightRT> \
  -DORACLE_PYTHON=python3 -DORACLE_PYTHONPATH=$PWD/build/materialx-oracle/site-packages
ctest --test-dir build --output-on-failure
```


### Per-hit MaterialX renderer completion update — 2026-11-12

LightUSD commits `cf31a7cf1` and `f8d0a4617` complete the current CPU spatial-render and AOV increment. The registered focused selection `tool-lusdrender-(materialx-validation|materialx-cpu-graph|bsdf-white-furnace|cli-robustness)` passed 4/4 after the changes. The position/image and node/lobe checks run as part of `tool-lusdrender-materialx-validation`. The full root build was not claimed: its Ninja log remains truncated and renderer objects were compiled with Clang `-O0` from generated commands. MaterialXView and OSL comparisons remain unrun because their configured Miniforge environment and renderer binaries are absent on this host.


### Non-default unified Fractal vector — 2026-11-12

- `Noise.lean` no longer requires a trig rotation for the 2D unified Fractal branch: that branch
  consumes the unrotated x/y coordinates and passes the authored angle as its third coordinate.
  The generator now covers jitter 1.25 (angle 22,500 degrees, exactly representable in binary32).
- The generated corpus contains 111 approximate vectors. LightRT commit `15a7857` passes
  `make -C examples/mtlxrender test-lean`: 1,247 vectors, zero failures. LightUSD commit
  `edb2cc678` passes `core_test_tydra` CTest and its direct harness reports 111/111 vectors.
  The native vector-copy gate passes for both consumers.
- Full conformance `ctest --test-dir build -j4 --output-on-failure` passes 19/19 in 112.45 seconds,
  including vector drift, axiom audit, LightRT replay, LightUSD replay and the 252-document corpus
  differential. Non-exact jitter-angle cases remain open.


### Exact non-default 2D unified-noise rotations — 2026-11-12

- `Noise.lean` now models the rational 2D half-turn at jitter 1.25. The generated vectors exercise
  unified Perlin and Cell with the rotated coordinates; the existing Fractal row at the same jitter
  covers its separate angle-as-z branch. This adds two approximate vectors (113 total).
- LightRT `make -C examples/mtlxrender test-lean` passed 1,249 vectors with zero failures. LightUSD
  `./build_ninja/src/test_tydra` passed and replayed 113/113, with no unsupported vectors; its
  optional OpenUSD VDB fixture remained skipped. The canonical native-copy gate passed for both
  consumers.
- Full conformance `ctest --test-dir build -j4 --output-on-failure` passed 19/19 in 112.78 seconds,
  including Lean build/runtime and axiom audit, native vector replay, OpenPBR structure and the
  252-document corpus differential. These selected exact half-turn cases do not close general
  non-exact jitter-angle conversion.


### Selected non-exact 2D unified-noise jitter — 2026-11-12

- The Lean vector generator now evaluates the renderer's binary32 2D angle, degree-to-radian,
  `cosf`, and `sinf` path for non-special jitter. It converts the resulting finite binary32
  coordinates back to exact dyadic rationals before applying the rational Perlin/Cell model. Two
  cases at jitter 1.12345 exercise non-axis-aligned Perlin and Cell rotations (115 approximate
  vectors total).
- LightRT `make -C examples/mtlxrender test-lean` passed 1,251 vectors with zero failures.
  LightUSD `./build_ninja/src/test_tydra` passed and replayed 115/115, with no unsupported vectors;
  its optional OpenUSD VDB fixture remained skipped. The native vector-copy gate passed for both
  consumers.
- `lake exe mtlxspec-gen --check --out ../../tests/generated/lean` passes. The native vector-copy
  gate passes for both consumers. LightRT reports 1,251 vectors with zero failures; LightUSD's
  `core_test_tydra` CTest passes after its direct harness replayed 115/115.
- Full conformance `ctest --test-dir build -j4 --output-on-failure` passes 19/19 in 112.14 seconds,
  including the Lean axiom audit and 252-document corpus differential. The vector generator uses
  Lean's binary32 `cosf`/`sinf` path for selected angles; arbitrary 3D axis rotations and broader
  float-rounding conformance remain open.


### Selected non-exact 3D unified-noise jitter — 2026-11-12

- The generator now models the `unifiednoise3d` binary32 path for the selected jitter 1.12345:
  normalize the authored `(0.1, 1, 0)` axis, convert the angle to radians, evaluate `cosf`/`sinf`,
  and apply Rodrigues rotation in the LightRT operation order. Perlin, Cell, and 3D Fractal rows
  exercise the rotated coordinates (118 approximate vectors total). These are runtime-generated
  vectors, not real-number proofs of binary32 arithmetic.
- LightRT `make -C examples/mtlxrender test-lean` passed 1,254 vectors with zero failures.
  LightUSD `./build_ninja/src/test_tydra` passed and replayed 118/118 with no unsupported vectors;
  the optional OpenUSD VDB fixture remained skipped.
- Focused LightUSD `core_test_tydra` CTest passed. Full conformance `ctest --test-dir build -j4
  --output-on-failure` passed 19/19 in 111.87 seconds, including generated-vector drift, LightRT
  replay, the axiom audit and 252-document corpus differential. Other jitter values, texture
  filtering, OpenPBR responses and hardware GPU parity remain open.


### Sheen distribution positivity proof — 2026-11-12

- `MtlxSpec.Bsdf.sheenD_nonneg` proves the Conty–Kulla sheen distribution is nonnegative for
  positive roughness and a half-angle cosine in [-1, 1]. The proof uses the nonnegative base
  `1 - cosHalf²`, nonnegative real exponentiation, and the positive normalization factor.
- `lake build MtlxSpec.Bsdf` passes. Full conformance `ctest --test-dir build -j4
  --output-on-failure` passes 19/19 in 124.72 seconds, including the Lean axiom audit, generated
  vector drift, both native vector replays and the 252-document corpus differential.


### Expanded non-default unified Fractal vectors — 2026-11-12

The Lean vector generator adds 2D Fractal at jitter 1.12345 and 3D Fractal at jitter 1.25. It also serializes boolean MaterialX ports as `true`/`false`; the prior numeric spelling was rejected as false by LightRT's XML reader. The corpus now has 120 approximate rows, including 26 unified-noise cases. LightRT replays 1,256 total rows with zero failures, and LightUSD's Tydra constant folder replays 120/120 supported approximate rows. The generator drift check and all eight canonical/native copy checks pass. Full conformance CTest passes 19/19 (106.31 seconds), including the 252-document dump differential and axiom audit; LightUSD `core_test_tydra` CTest passes 1/1. General arbitrary jitter-angle proof and broader noise coverage remain open.


### Named source-connected graph outputs — 2026-11-12

`MtlxSpec.Graph` now represents named graph-output connections and evaluates their literal,
interface, and node-port sources. `DenotesGraphOutput_node_iff` proves that a named output
connected to a node port has exactly that port's denotation. `Test.GraphFlatten` exercises an
implementation output connected to an internal node port, and `mtlxspec-test` checks that
connection at runtime. This prepares the implementation graph for call-output contract proofs;
the follow-on `graphCallSem` model and `Denotes_graphCallSem_call_iff` now derive the contract
for inputless graph-call nodes. `flattenCallSources` now substitutes mapped call inputs as original graph sources, with a concrete
connected-node regression. General denotation integration with call outputs and caller-node
rewrites remains open.
`lake exe mtlxspec-test` reports all checks passed, and full conformance CTest passes **19/19**
in 118.67 seconds, including the axiom audit and 252-document dump differential.


### Non-default unified Worley Solid vectors — 2026-11-12

The Lean generator adds 2D and 3D unified-noise Worley Solid cases at feature jitter 1.25. Both native evaluators pass: LightRT replays 1,258 total vectors with zero failures, and LightUSD's Tydra constant folder replays 122/122 approximate vectors. The corpus now contains 28 unified-noise cases, including 20 selected non-default cases. Generator drift, all eight native-copy checks, the focused LightUSD CTest, and the full conformance suite pass; the latter is 19/19 in 103.41 seconds, including the axiom audit and 252-document dump differential. General arbitrary jitter-angle proofs, mip/derivative filtering and broader color-space coverage remain open.


### Graph-call contracts from connected outputs and inputs — 2026-11-12

`graphOutputValue` selects the unique denoted value of a named graph output, and `graphCallSem`
uses that value as the semantics of an inputless graph-call node. `Denotes_graphCallSem_call_iff`
proves the call denotation is equivalent to the output's source denotation. The
`graphCallSemWithInputs` extension evaluates call-site input bindings and maps their values to
implementation interfaces; its denotation theorem states the input-source and output-source
conditions explicitly. `Test.GraphFlatten` proves an output-backed call with a node-connected
input and a body interface. This remains a noncomputable denotational model, not the production
MaterialX evaluator. The general flattening theorem still receives its call-output contract as a
premise, and that theorem does not yet use the new source-preserving `flattenCallSources` transformation.
The source-preserving transform has a connected-node regression, but its general denotation link
remains open.
`lake exe mtlxspec-test` reports all checks passed. Full conformance CTest passes **19/19** in
121.77 seconds, including the Lean axiom audit and 252-document dump differential.


### Graph-call output preservation through flattening — 2026-11-12

`Denotes_graphCall_flattenCall_output_iff` composes the connected-input call contract with
`Denotes_flattenCall_body`: when every successful evaluation of the call inputs yields the
interface bindings supplied to `flattenCall`, a call output connected to a named implementation
node port denotes exactly the copied node port in the value-bound flattened graph. A separate
`flattenCallSources` now retains a caller node source through interface substitution; `Test.GraphFlatten`
checks that the copied body still reads the seed node and produces its value. A generic denotation
link for source-preserving substitution and arbitrary caller graphs remains open. `lake exe mtlxspec-test`, the generator drift
check, page build, and full CTest all pass; CTest reports **19/19** in 225.24 seconds, including
the axiom audit and 252-document dump differential.


### Derivative-aware texture footprint filtering — 2026-11-12

`sampleImage2DGrad` models LightRT's bounded derivative policy over exact rationals: use the
selected point filter while the maximum horizontal and vertical derivative spans are each at most
one texel, then average the selected filter over a fixed 4×4 center grid. `Test.Main` checks both
branches and constant-mode center rejection. LightRT and LightUSD native texture tests check the
corresponding sub-texel and wide-footprint results. This covers the current CPU supersampling
behavior; mip-pyramid construction and level selection remain open. Full conformance CTest passes
19/19 in 77.15 seconds, including the axiom audit and 252-document corpus differential. The
LightUSD wrapped focused CTest printed 1/1 passed while `scripts/xctest.sh` returned status 1; the
direct test executable exits 0, consistent with the existing wrapper issue in the resume note.

`TextureMipRounding`, `textureMipHalf`, `textureMipLevelSize`, and `textureMipLevels` separately
model mip dimension rounding and the number of levels under round-down or round-up policies,
following the bounded arithmetic used in TinyEXR's `Tiles.lean`. Positivity is proved for each
dimension and for the final rectangular level count; runtime checks cover odd dimensions. MaterialX
does not mandate these mip policies, and mip generation/selection remains outside this model.


### Texture mip level counts — 2026-11-12

`TextureMipRounding` now models round-down and round-up dimension halving, per-axis mip level sizes,
and the rectangular level count. The dimension and count functions have positivity proofs; runtime
checks cover odd dimensions and rectangular textures. The model follows TinyEXR's bounded
dimension-count arithmetic but is an implementation policy, not a MaterialX requirement. No native
mip-generation or level-selection behavior is claimed. Full conformance CTest passes 19/19 in
74.37 seconds, including the axiom audit and 252-document dump differential; `node pages/build.mjs`
also passes.


### Burley diffuse response bounds — 2026-11-12

`burleyDiffuseFd90_bounds` and `burleyDiffuseFactor_bounds` show that both the grazing factor and
the modified Schlick response stay in `[1/2, 5/2]` for roughness, half-vector cosine and incident /
exitant cosines in `[0,1]`. `burleyDiffuseBrdf_nonneg` then proves nonnegative pointwise response
for nonnegative albedo. This is a formula-level physical-domain result; hemispherical energy and
native LightRT parity remain open. Full conformance CTest passes 19/19 in 76.82 seconds, including
the axiom audit and 252-document differential; `node pages/build.mjs` also passes.


### Isolated LightRT GGX point-response vectors — 2026-11-12

`MtlxSpec.Bsdf` now names LightRT's separable-Smith isotropic GGX response separately from the
MaterialX height-correlated `ggxG2`. The Lean generator emits four point-response fixtures for
the native CPU dielectric lobe, covering multiple roughnesses, IORs, specular weights, colors and
direction pairs. The LightRT test calls `bsdf_eval_lobes` and compares its specular result to these
fixtures; the conformance suite checks the canonical generated copy and runs the native test.
`make test-bsdf-response`, `make test-white-furnace`, and full conformance CTest pass (**20/20**,
73.07 seconds), including the axiom audit and 252-document corpus differential; `node pages/build.mjs`
passes. This is a narrow renderer-model regression: height-correlated visibility, coat, sheen,
transmission, diffuse responses and LightUSD GPU parity remain outside this check.


### Additional unified-noise jitter vectors — 2026-11-12

The approximate corpus adds 20 vectors at jitters 0.7345 and 1.07123. The new cases cover 2D and
3D Perlin, Cell, Fractal, Worley Distance and Worley Solid paths, exercising non-special rotation
angles and the feature-jitter branches. Both native consumers pass: LightRT replays 1,324 total
vectors; LightUSD's Tydra folder replays 167/167 approximate vectors with no unsupported cases.
The native vector-copy and generator drift checks pass, as does full conformance CTest (**20/20**,
67.82 seconds), including the Lean axiom audit and 252-document corpus differential. The direct
LightUSD Tydra test passes; its optional VDB fixture remains skipped unless the upstream fixture
path is configured. This broadens sampled jitter coverage; arbitrary-angle proof and exhaustive
jitter coverage remain open.

### Texture mip pyramids and trilinear LOD — 2026-11-12

The Lean texture model now constructs round-up and round-down 2D box-filtered pyramids through
1×1, including clamped edge replication or omitted odd edges, and samples between levels with
trilinear interpolation at an explicit LOD clamped to the available chain. Exact runtime cases
cover 2×2 and odd 3×3 inputs, multiple fractional/integer LODs, and both LOD clamp bounds. The
LightRT texture cache exposes an opt-in round-up pyramid built in linear RGBA after sRGB decode,
trilinear sampling, and derivative-footprint LOD selection. Its native test checks odd-width edge
preservation and terminal averages as well as the color-space and LOD behavior. MaterialX does
not prescribe mip construction or LOD selection; the renderer's default path remains bounded
4×4 footprint supersampling. LightUSD's vendored MaterialX cache now exposes opt-in round-up
linear-RGBA mip preload; when present, derivative-aware image evaluation selects trilinear LOD.
A focused native test checks a 2×2 terminal average and sRGB decoding before reduction. The shared
Tydra texture decoder and other consumers do not yet use this mip path. `make test-texture` passes. Full conformance CTest passes **21/21** in 77.10 seconds with no skips, including the axiom
audit and 252-document corpus differential; `node pages/build.mjs` and `git diff --check` pass.


### Selected cmlib color conversions — 2026-11-12

Texture.lean applies column-major 3×3 rational matrices using the exact decimal coefficients
from MaterialX cmlib's ACEScg-to-linear-Rec.709 and linear-AdobeRGB-to-linear-Rec.709 graphs.
Real-valued definitions model the cmlib gamma 1.8, 2.2 and 2.4 Rec.709 curves, plus gamma-2.2
AP1 and gamma-563/256 AdobeRGB conversions. The model proves nonnegative gamma-decoded channels
and unchanged color4 alpha. LightRT's in-memory MaterialX fixture checks the two matrix outputs
and both gamma-before-matrix paths, including negative-input clamping. The focused texture
regression and Lean runtime checks pass. This covers selected cmlib conversions only: automatic
document-wide color management, newer color-space names, and LightUSD conversion remain open.
Full configured conformance CTest passes 21/21 in 77.11 seconds with no skips, including the axiom audit and 252-document corpus differential; node pages/build.mjs and git diff --check pass.


### Selected cmlib gamma color conversions — 2026-11-13

The cmlib gamma models now include Rec.709 exponents 1.8, 2.2 and 2.4, plus gamma-2.2 AP1 and
gamma-563/256 AdobeRGB conversions composed with their linear Rec.709 matrices. The real-valued
model clamps encoded values below zero before applying the power and proves each decoded channel
is nonnegative; color4 wrappers preserve alpha. LightRT's MaterialX fixture checks the order of
max, power and matrix evaluation for AP1 and AdobeRGB, using negative red input. Lean build/runtime,
LightRT make test-texture, and full configured CTest pass **21/21** with no skips (77.11 seconds);
the page build and both diff checks pass. LightUSD's built-in ColorTransform now matches the cmlib Rec.709 gamma-1.8/2.2/2.4 curves and AP1 gamma-2.2 / AdobeRGB gamma-563/256 encoded-to-linear paths for positive RGB, in addition to the selected linear matrices. ColorTransform preserves negative signs through its transfer curves, while these cmlib graphs clamp negative encoded inputs; this parity claim does not cover negative channels. Automatic document-wide color management and broader color-space coverage remain open.


### LightUSD MaterialX mip sampling — 2026-11-13

The LightUSD vendored MaterialX texture cache now has an opt-in preload that builds a round-up
box-filtered mip chain in linear RGBA before freezing the cache. Derivative-aware image-node
sampling uses log2 footprint LOD and trilinear interpolation when those chains are present;
regular preload retains the existing bounded 4×4 footprint behavior.
`CreateMaterialXSurfaceRuntime` exposes a `buildMipmaps` switch. The new CPU regression evaluates
real MaterialX image nodes and checks the 2×2 terminal average plus sRGB decoding before mip
reduction. The focused LightUSD test passes, and full conformance CTest passes **23/23** in
63.05 seconds, including the Lean axiom audit and 252-file corpus differential. The shared Tydra
texture decoder and non-MaterialX consumers remain outside this increment.


### Legacy MaterialX upgrade differential — 2026-11-13

`lmtlxinfo --upgrade` exposes LightUSD's supported legacy upgrade path to the dump harness, and
`oracle_dump.py --upgrade` enables the corresponding MaterialX 1.39.5 reference path. The
`upgrade_diff_legacy` CTest compares `syntax_1_22.mtlx`, `syntax_1_25.mtlx`, and
`syntax_1_36.mtlx` through `syntax_1_38.mtlx` against the reference with TestSuite libraries
loaded; all five upgraded dumps are byte-identical. LightUSD commits `1ff76163b`, `71a92ad18`,
`5f6308945`, and `78dfaab81` add 1.22 opgraph,
parameter, graph-output, shader and material conversion; 1.25 shader-input and material-override
migration; direct `MtlxDocument` assertions for both formats; typed `look`/`materialassign` parsing
with geometry and collection selector coverage; and `unit`/`unittype` accessors on parsed inputs.
The earlier 1.36–1.38 oracle comparisons exposed and fixed matrix inversion,
rotate/compare/transform, combine/separate and geomprop migrations; 1.37 shaderrefs and node
parameters; and 1.38 legacy swizzle nodes, authored normal/tangent frame preservation, and generated
node ordering/naming. LightUSD `test_mtlx_lean_vectors` passes 212 checks. Full conformance CTest
passes **24/24** in 138.14 seconds, including the 252-document corpus comparison and Lean axiom
audit. Unit conversion, assignment resolution/application, and broader pre-1.39 differential
coverage remain open.


### VDF coefficient-weight interpretation — 2026-11-13

`MtlxSpec.Bsdf` now models both coefficient-wise weighting and the MaterialX MDL source's
absorption-coefficient expression. Lean proves their difference is `1 - weight` for each
channel and proves the zero-weight witness. For example, weight 0.2 and absorption 0.1 yield
0.02 and 0.82 respectively. The PBR specification describes both a normalized VDF phase
function and separate coefficients, so coefficient-wise scaling is an explicit interpretation
of the generic distribution-multiply equation, not a uniquely established normative reading.
This is a source-level comparison with the 1.39.6 MDL implementation, not an MDL rendering
result or a confirmed spec discrepancy. The full Lean model builds and its axiom audit passes
902 theorems; this does not establish complete volume transport or renderer parity.


### Volume emission source correction — 2026-11-13

The Lean transfer model previously multiplied the MaterialX EDF emission source by the
absorption coefficient. PBRSpec lines 423–431 instead place the MaterialX EDF output directly
in the equation of transfer; its comparison to Pharr uses absorption multiplied by a differently
defined emitted radiance. `volumeEmissionSource` now represents the MaterialX source directly,
while `pharrVolumeEmissionSource` names the alternate convention. A zero-absorption witness
distinguishes the two. The Lean model and runtime checks build and pass; the axiom audit covers
907 theorems. This correction does not imply complete volume-renderer or reference-image parity.

### LightUSD sampled volume API — 2026-11-13

LightUSD `cd2dbb7f3` exposes sampled RGB absorption, scattering, emission and anisotropy through Tydra, using resolver-backed texture reads, a decoded-memory limit and bounded graph traversal. Its Tydra, evaluator and viewer bridge executables pass, and the full `lusdview` target builds and links. CTest reports both focused tests passed; the Xvfb wrapper exits 1 after CTest finishes. The API uses fixed position and directions and does not yet apply volume materials to render scenes or implement volume transport. Reference-image and GPU parity remain open.

### CPU MaterialX volume preview — 2026-11-13

LightUSD `5752ab2c7` evaluates retained volume look graphs against resolved VDB fields during CPU ray marching and integrates RGB absorption, scattering and EDF emission. The preview assumes unit isotropic incident radiance; scene-light scattering, multiple scattering and GPU parity remain open. LightUSD `0cf157b03` integrates overlapping MaterialX and legacy fog over shared ray intervals, with scene-order and opaque-occlusion regressions; spatially varying media still use stepwise approximation. An OpenUSD VDB regression covers field-driven and zero-extinction emission, RGB absorption, defaults, invalid coefficients, time, view transforms and worker determinism. CTest reports three focused tests passed; its Xvfb wrapper exits 1 after CTest finishes.

### CPU volume lighting and phase lobes — 2026-11-13

LightUSD `678cee0ef` adds finite and dome-light single scattering, geometry and level-set shadows, and RGB extinction along light rays through fog. `34598c1ee` samples rectangular, disk, cylindrical, and sphere lights; `d9304048e` samples mesh emitters. These previews use bounded deterministic quadrature and do not implement multiple scattering or GPU parity. `fc19d4971` preserves up to 64 distinct anisotropic scattering lobes in the vendored evaluator and Tydra sample, rejects overflow, and evaluates each lobe separately in the CPU marcher. Tests cover branch-order invariance, individual RGB phase responses at matched extinction, and lobe overflow. Four focused Tydra and CPU-renderer CTests reported passing; the Xvfb wrapper exited 1 after CTest completed. The standalone mip evaluator passed. The legacy standalone evaluator test failed its projection-filter check; an isolated build using the pre-change evaluator failed the same check. Cross-renderer parity, reference images, full OpenPBR responses, and the other plan items remain open.

### Standalone evaluator regression repair — 2026-11-13

LightUSD `6a93efad6` updates the standalone evaluator regression to use MaterialX's `closest` filter token instead of `nearest`, and expects unsupported measured EDF profiles to be rejected rather than silently treated as uniform emission. It adds direct C-level coverage of distinct volume scattering lobes. The standalone evaluator now passes; four focused CTests reported passing, including the mip evaluator, Tydra, and the projection parity test, which reported one backend passed. The Xvfb wrapper exited 1 after CTest completed. This repairs test expectations and does not establish wider projection or cross-renderer parity.

### Native LightRT volume evaluator parity — 2026-11-13

LightRT `35b50a3` ports LightUSD's volume-specific closure validation, RGB VDF/EDF weights, distinct anisotropic phase lobes, and 64-lobe overflow failure to the native MaterialX evaluator. Its new native test covers color-weighted closures, equal and distinct phase lobes, the limit, unresolved or cyclic connections, unsupported closures, and measured EDF rejection. The native renderer and test targets build; native CTest reported 2/2 passed, while the Xvfb wrapper exited 1 after CTest. The staged evaluator passed 1,344 Lean-generated vectors, and the same volume fixture passed against LightUSD's evaluator. This establishes these evaluator checks only: the native renderer does not yet consume MaterialX volume closures for full volume transport, and GPU, reference-render and broader plan parity remain open.


### Source-connected graph-call input correspondence — 2026-11-13

Successful call-input evaluation now determines each looked-up source and its value, including duplicate input names under the existing first-lookup semantics. Source-preserving graph-call flattening derives interface correspondence from preservation of caller node-port inputs; literal and interface sources require no separate premise. A leaf-input theorem discharges node-source preservation when caller and flattened lookups resolve to the same non-call leaf, and a concrete connected-input regression uses it. The Lean project builds, its regression suite passes, generated vectors are unchanged, and the axiom audit checks 930 theorems using only the allowed foundations. Preservation for deeper upstream graphs, namespace/lookups, successful input evaluation, and general caller output equivalence retain explicit assumptions.


### Upstream caller-region graph preservation — 2026-11-13

`evalNode_region_congruent` proves equal finite-fuel evaluation for dependency-closed regions with preserved lookup and operation semantics; cycles are permitted. Its graph-call specialization derives the input-source preservation needed by source-connected flattening for a region of arbitrary depth whose lookups are unchanged and whose operations are not the removed call. A concrete regression proves a call output equivalent to its flattened body when fed through two upstream nodes. Body and region lookup conditions, region closure, successful input evaluation, and general caller equivalence remain assumptions; this is not yet a full well-formedness-to-flattening theorem. The Lean build and regression suite pass, generated vectors are unchanged, and the axiom audit covers 933 theorems with only allowed foundations.


### Structural graph lookup derivations — 2026-11-13

Retained caller lookups in `flattenCallSources` now follow from the transformation, even if appended body names collide; this removes the caller-lookup premise from the existing closed-caller equivalence theorem. An injective namespace disjoint from retained caller declarations derives the body lookup condition. The combined graph-call output theorem derives both caller-region and body lookup equalities from explicit namespace, declared-region, closure, exclusion, non-call and successful-input assumptions. A two-hop regression instantiates the structural theorem and separately checks caller precedence under a body-name collision. The Lean build and regression suite pass, generated vectors are unchanged, and the axiom audit covers 950 theorems using only allowed foundations. The general multi-output call contract, automatic structural well-formedness and full caller equivalence remain open.


### Source-level graph-call outputs — 2026-11-13

Source-preserving graph-call output equivalence now applies to any declared output source: a renamed body node port, a literal, or a caller-mapped or fallback interface. Under the existing structural conditions it derives the source correspondence and body lookups, and it proves undeclared outputs have no call denotation. A multi-output regression covers all source kinds, an unmapped interface fallback and a missing output. The Lean build and regression suite pass, generated vectors are unchanged, and the axiom audit covers 956 theorems with only allowed foundations. This is a per-output source theorem: the current caller rewrite still routes every call port to one replacement node, so general per-port caller rewiring and full caller equivalence are not yet proved.

### Port-aware graph-call flattening — 2026-11-13

The Lean graph model now rewrites each graph-call output port independently to its copied node, literal, or interface source. An undeclared port routes to a fresh absent node and remains undefined. `Denotes_flattenCallPorts_caller_equiv_of_fresh_names` proves downstream caller equivalence for a single call given namespace and sentinel freshness, a dependency-closed upstream input region, successful input evaluation, closed caller dependencies, and non-call operations elsewhere. These structural conditions are premises, not consequences of general well-formedness. A regression checks four different routes summing to 52 and a missing port with no denotation. Arbitrary nested or multiple calls remain outside this theorem.

### Direct caller graph outputs — 2026-11-13

The port-aware rewrite now also transforms caller graph outputs. A source-level equivalence lemma and a graph-output theorem cover direct references to any call port, retained caller nodes, literals and interfaces, including missing ports. The specialized single-call theorem inherits the prior freshness, input-region, successful-input, closure and non-call assumptions and additionally requires referenced non-call output nodes to be declared. Regression proofs check a direct literal-routed output and an undefined missing output. Nested or multiple calls and automatic well-formedness derivation remain open.

### Height-correlated GGX visibility — 2026-11-13

LightRT `5827793` and the LightUSD vendored BSDF now use height-correlated Smith G2 for the isotropic base and coat GGX lobes instead of the separable approximation. `lightRtGgxSmithG2_eq_ggxG2` proves the implemented isotropic expression agrees with the PBRSpec G2 for unit directions above the surface. Five generated point-response vectors include a grazing case; native and vendored evaluators pass them. The native MaterialX suite passes, including its 108-case white-furnace sweep. The native golden-image check passes 26/26 at RMSE tolerance 0.02; the largest reported RMSE is 0.016259. The LightUSD renderer builds and four focused CPU CTests pass; one volume fixture skips and three GPU parity tests time out in the private Xvfb environment. This establishes the Smith visibility term and selected point responses only; anisotropic and complete OpenPBR response parity remain open.

### CPU energy-compensated rough diffuse — 2026-11-13

LightRT `5eaf175` and the LightUSD vendored CPU BSDF evaluate energy-compensated Oren–Nayar for OpenPBR diffuse roughness and explicitly compensated Oren–Nayar closures. The LightUSD bridge carries the selection and preserves separate diffuse and specular roughness. Ninety-six point cases compare against independently evaluated reference equations, including fractional weights and grazing angles; four white-furnace cases cover roughness 0.25 and 1 at normal and grazing views. The native suite and all 26 golden comparisons pass. Lean now proves reciprocity of the single-scatter, multi-scatter and combined EON formulas. The renderer still approximates composition of multiple diffuse closures and coat/subsurface interaction; uncompensated and Burley rough diffuse, GPU parity and full OpenPBR response parity remain open.

### CPU qualitative Oren–Nayar and Burley diffuse — 2026-11-13

LightRT `853120a` and the LightUSD vendored CPU BSDF select separate qualitative Oren–Nayar, Burley and energy-compensated Oren–Nayar responses. Standard Surface uses qualitative Oren–Nayar; explicit Burley and Oren–Nayar closure nodes select their respective models. Ninety-six point cases check the first two models against the reference equations, including grazing angles and Burley at zero roughness. Native `make test`, 73 node-evaluation checks and all 26 golden comparisons pass. LightUSD Tydra tests and six focused CPU CTests pass, including a standard-surface render comparison; the Xvfb wrapper returns status 1 after CTest reports success. Lean additionally proves Burley reciprocity. These are isolated-lobe checks; the renderer still approximates mixing multiple diffuse closures and their coat/subsurface composition, and GPU and complete OpenPBR response parity remain open.

### CPU diffuse closure mixtures — 2026-11-13

LightRT `a46887c` and the LightUSD CPU path retain up to 32 individual diffuse closures, with their models, colors, roughness and weights. Additive, mix and scalar-multiply branches contribute each lobe separately; evaluation fails when the bound is exceeded. Native integrators report such a failure and terminate the affected path. A three-lobe regression compares the sum with isolated responses, verifies the 32/33 boundary, and a LightUSD bridge regression checks retained parameters. A CPU validation render matches a weighted mixture of separately rendered components. The native suite, 26 golden comparisons and five focused LightUSD CPU CTests pass; the Xvfb wrapper exits 1 after CTest reports success. This covers diffuse-only horizontal composition; mixed non-diffuse closures, vertical layer transmittance, coat/subsurface interactions and GPU parity remain open.

### RGB-weighted diffuse closures — 2026-11-13

LightRT `4271ac7` and the LightUSD CPU evaluator preserve color-valued `multiply` weights per channel and apply them after each diffuse lobe response, including nonlinear energy-compensated Oren–Nayar. Literal and connected color factors and either input ordering are covered by a three-lobe point-response regression. LightUSD carries those weights through its CPU bridge, and its validation render compares an RGB-scaled closure with the unscaled result. The native suite, 26 golden images, bridge test and five focused LightUSD CPU CTests pass; the Xvfb wrapper returns status 1 after CTest reports success. Color scaling of non-diffuse closures still uses the legacy scalar approximation; non-diffuse mixing, vertical layering and GPU parity remain open.

### CPU sheen response and mixtures — 2026-11-13

LightRT `99a4941` and the LightUSD CPU path retain up to 32 Conty–Kulla sheen closures with separate colors, roughness, scalar and RGB weights. The point-response formula now uses the reference low-roughness floor and denominator. A three-lobe regression checks independently calculated responses, weighted mixtures, RGB multipliers and the 32/33 limit. The LightUSD CPU environment preview uses the MaterialX directional-albedo fit for sheen; it is an irradiance approximation for nonuniform environments. Lean proves reciprocity and nonnegativity of the modeled sheen BRDF. Non-sheen closure mixtures, vertical layering, GPU parity and complete OpenPBR response parity remain open.

### Zeltner sheen mode — 2026-11-13

LightRT `ae93885` evaluates the authored `zeltner` sheen mode using the MaterialX genglsl LTC and directional-albedo fits; the default remains Conty–Kulla. The CPU LightUSD bridge retains the mode per lobe, and environment preview uses the corresponding directional-albedo fit. Point-response checks compare against an independently evaluated fit at multiple view and light directions, including grazing angles. The native suite, LightUSD bridge test and four focused CPU CTests pass, including an image test distinguishing the modes and checking their mixed response. The Xvfb wrapper returns 1 after CTest reports success. This does not establish reference image parity, general layering, GPU parity or a Lean proof of the Zeltner fit.

### Unfilled closure mix defaults and headless verification — 2026-11-13

LightRT `398db9a` and LightUSD `565d2fc51` default an unauthored BSDF, EDF or VDF mix weight to zero, as specified by their pbrlib nodedefs. File loading already injects this default; the evaluator fallback matters for in-memory graphs without injected defaults. Regressions remove the injected value, fail against the previous evaluator, and pass after the fix. LightRT's native suite and both focused LightUSD CTests pass.

The earlier `xctest.sh` status-1 runs used an Xvfb whose display socket could not be created inside the filesystem sandbox; `xdpyinfo` confirmed the display was unavailable. The four focused Zeltner/sheen CTests were rerun outside the sandbox under a private Xvfb, with all passing and wrapper exit 0. The new default regressions also passed under that verified Xvfb. These CPU tests do not establish GPU or external reference-renderer parity.

### Opaque diffuse vertical layers — 2026-11-13

LightRT `1daffcb` and LightUSD `d6297e747` apply the MaterialX vertical-layer throughput for opaque diffuse tops, including mixed, added, response-scaled and nested diffuse top graphs. The top's authored coverage determines its throughput; scaling its response does not scale that throughput in the genglsl reference. The bounded traversal leaves unsupported angle-dependent top models on the previous approximation. Independent coefficient regressions fail against the previous additive layer implementation and pass with the change; the native suite and 26 golden images pass; three focused LightUSD CTests pass under a verified private Xvfb, including the layered image comparison. This is not general layer or OpenPBR parity: sheen, dielectric and conductor top throughput depend on direction, and normal handling and GPU execution are not covered by this increment.

### Standalone path-tracer view direction — 2026-11-13

LightRT `1f01253` supplies the surface-to-view direction at every hit in both standalone path tracers. Previously the context remained zero, breaking viewdirection-dependent nodes and directional emission. A self-contained plane/emission image test runs both tiled CPU and the newly selectable CPU wavefront path at two camera positions; it fails independently against each pre-fix path and passes after the fix. LightRT's full native suite and 26 golden renders pass. The standalone CMake registration passes under private Xvfb, using the freshly built make binary; the full configured conformance suite passes 25/25 in 65.85 seconds. LightUSD's per-hit MaterialX runtime already supplied its view vector. GPU ray execution remains unverified on this host.

### View-dependent sheen layer throughput — 2026-11-13

LightRT `e700f11` and LightUSD `b1b9ce29b` compute the MaterialX reference directional-albedo throughput for Conty–Kulla and Zeltner sheen tops at graph evaluation time, using the surface normal and view direction. The existing bounded traversal composes those values for mixed, scaled and nested top graphs. Independent fit calculations check both modes at three view angles and fail against the previous additive behavior. The native suite, 26 golden renders and four focused LightUSD CTests pass, including a per-hit sheen-layer image check. This evaluates throughput at the supplied shading context and does not provide per-lobe normals, general dielectric/conductor layering, GPU parity or external reference-renderer comparisons.

### Layer fraction-budget algebra — 2026-11-13

The Lean BSDF algebra proves that a convex mix or vertical layer preserves an assumed per-channel, pointwise response-plus-transmittance budget. It also proves that layering distributes over mixing either the top or base, that transparent layers are identities, and that an arbitrary finite stack preserves the assumed budget and has transmittance equal to the product of its layers. The budget is an explicit hypothesis suitable for normalized fractions; an arbitrary BRDF sample is not a hemispherical reflectance, so these results do not prove integrated energy conservation. The Lean build, runtime tests, vector drift check and axiom audit pass (4/4 CTests). Full native interface-lobe parity and direction-dependent layering remain open.

The reference conductor closure uses opaque coverage transmittance `1 - weight`. Before the subsequent CPU conductor-mixture change, LightRT mapped an explicit conductor into a global metalness parameter, suppressing diffuse base response. Applying the coverage factor alone could not implement conductor-over-diffuse layering; an independent conductor lobe was needed.

### Isotropic conductor response building block — 2026-11-13

LightRT `78d407a` and LightUSD `670e0df1a` add an isolated unit-weight isotropic MaterialX conductor BRDF with conductor Fresnel, GGX NDF and correlated Smith G2, and the genglsl directional-albedo energy compensation fit. Six independent high-precision equation vectors cover several roughnesses and view/light cosines, including grazing and near-smooth cases; a 60-digit Decimal reference recalculates them and checks both native copies for drift; finite smooth and hemisphere-boundary cases are also checked. The LightRT native suite, standalone CMake test and LightUSD CTest pass. AddressSanitizer/UBSan pass with leak detection disabled because LeakSanitizer cannot run in the sandbox. At this increment the building block was not yet wired into closure evaluation or rendering; the subsequent CPU conductor-mixture change addresses the covered isotropic mixing and layering cases.

### Independent CPU conductor closures — 2026-11-13

LightRT `8967e2a` and LightUSD `a4bfed021` retain up to 32 conductor closures with separate IOR, extinction, alpha, scalar and RGB weights. The CPU evaluates their isotropic MaterialX response independently, so conductor/diffuse mixes and conductor-over-diffuse layers preserve the diffuse branch; overflow fails explicitly. The GPU-facing aggregate fields remain an approximation. LightUSD's environment preview separately evaluates each lobe with a Schlick split-sum approximation, not the exact conductor Fresnel or energy compensation integral. Graph tests cover mixtures, RGB scaling, zero/partial coverage, sampling/PDF consistency, numerical white-furnace bounds and the 32/33 boundary; independent point vectors and per-hit image checks pass. The native suite, 26 golden renders, LightUSD bridge and four focused CTests pass; the full configured conformance suite passes 28/28 in 62.43 seconds. The graph test also passes ASan/UBSan with leak detection disabled in the sandbox. At this increment, anisotropic/retroreflective/thin-film conductors, arbitrary per-lobe normals, general dielectric/transmission composition, GPU parity and external reference images remained open.

### Anisotropic conductor direct response — 2026-11-13

LightRT `7dc1d03` and LightUSD `fe9a61edb` retain both conductor roughness axes and the evaluated world-space tangent per lobe. CPU direct BSDF evaluation uses the MaterialX genglsl anisotropic GGX distribution, while its G2 and energy-compensation fit use the geometric mean of the axes, as in that reference. Four independently recalculated 60-digit vectors, lobe/axis routing checks and directional-light tangent-rotation renders on both standalone CPU integrators pass. The LightRT suite, 26 golden renders, standalone CMake render test, LightUSD bridge and four focused CTests pass; the full configured conformance suite passes 29/29 in 63.06 seconds. ASan/UBSan pass with leak detection disabled in the sandbox. At this increment sampling used an isotropic proposal; the subsequent sampling change supplies anisotropic proposals. The LightUSD environment preview remains rotationally averaged. Thin film, retroreflection, arbitrary per-lobe normals, GPU parity, reference images and broader OpenPBR response parity remain open.

### Anisotropic conductor sampling — 2026-11-13

LightRT `99e5a9e` and LightUSD `5b5b883a2` use separate anisotropic GGX NDF proposals for retained conductor lobes, with their tangent frames, scalar/RGB selection weights and a corresponding mixture PDF. The proposal clamps each axis to at least `1e-4` for float stability; the evaluated BRDF retains its `1e-8` floor, so near-delta sampling can still have high variance. Lobe probabilities are normalized without an unrepresented residual; generic GGX evaluation avoids smooth-normal cancellation and uses the exact reflection Jacobian. Independent PDF calculations, rotated sample-distribution checks, nonfinite-input checks and Monte Carlo versus numerical hemisphere quadrature pass for isotropic and anisotropic conductors; the smooth-normal PDF check fails against the prior implementation. The native suite, 26 golden renders, LightUSD bridge and four focused CTests pass; the full conformance suite passed 29/29 in 62.46 seconds for the initial sampling change. Follow-up LightRT `ac60f55` and LightUSD `2e5105bb6` guard nonfinite aggregate specular roughness; the strengthened regression fails against the prior code, and the native suite plus four focused LightUSD and conformance tests pass after that guard. ASan/UBSan pass with leak detection disabled in the sandbox. This is NDF sampling, not MaterialX's VNDF sampling; the environment preview, thin film, per-lobe normals, GPU parity and reference images remain open.

### Anisotropic conductor visible-normal sampling — 2026-11-13

LightRT `862e1f6` and LightUSD `4e462a2f2` sample anisotropic GGX visible normals using a stretched-view spherical-cap proposal for each retained conductor lobe. The reported reflection PDF uses the direction-dependent anisotropic Smith G1 corresponding to that proposal; MaterialX genglsl instead uses a geometric-mean roughness in its G1 PDF, so this choice matches the sampled distribution rather than claiming exact reference-PDF parity. At a grazing view, independent numerical integration of the reported PDF agrees with sampled frequencies in four hemisphere bins for both tangent orientations; the new check fails against the prior NDF sampler. Existing PDF, mixture and Monte Carlo versus quadrature checks also pass. In one 200,000-sample grazing experiment the new proposal accepted 174,078 directions versus 131,880 for the old proposal. The native suite and 26 golden images, LightUSD bridge and four focused CPU CTests pass; the full conformance suite passes 29/29 in 61.65 seconds. ASan/UBSan pass with leak detection disabled in the sandbox. The proposal retains its `1e-4` axis floor while the evaluated BRDF uses `1e-8`, so near-delta sampling can still have high variance. The environment preview remains rotationally averaged; thin film, retroreflection, per-lobe normals, general layering, GPU parity, external reference images and complete OpenPBR response parity remain open.

### Conductor thin films on the CPU — 2026-11-13

LightRT `786c4ad` and LightUSD `9d0ff2b07` retain thickness and film IOR per conductor closure and evaluate the MaterialX genglsl Airy interference and its normal-incidence energy-compensation Fresnel. Two graph-level point responses are checked against an independent complex-amplitude Fresnel oracle (`tests/conductor_film_reference.py`); a mixture check preserves two different films. The native CPU and wavefront CPU integrators render distinguishable films under a directional light. The LightUSD bridge retains both parameters, and its validation renderer checks film differences and mixture weights. Its environment preview uses film-aware mirror/split-sum blending with geometric-mean roughness; it remains an approximation, omits the full compensation integral and rotationally averages anisotropy. The native suite, 26 golden comparisons, bridge and four focused LightUSD tests pass; ASan/UBSan pass with leak detection disabled in the sandbox. The configured conformance suite including the independent oracle passes 30/30 in 64.52 seconds; after that run the expanded native rendering and LightUSD validation checks also passed individually. This covers conductor closures only; general layered dielectric/transmission films, retroreflection, arbitrary per-lobe normals, external reference images and complete OpenPBR response parity remain open.

### Per-conductor normal frames — 2026-11-13

LightRT `c3339f4` and LightUSD `ff15fb8f7` retain an evaluated normal for each conductor closure. CPU response, anisotropic visible-normal sampling and mixture PDFs use each lobe's forward-facing frame; the lobe cosine is converted to the common surface-cosine convention used by the integrator. The common surface shading hemisphere still clips accepted directions, and arbitrary shading normals are not proven energy conserving. LightUSD's environment preview uses each lobe normal for its view cosine and reflected direction, but remains a rotationally averaged split-sum approximation. A mixed-normal graph checks per-lobe point responses, a hemisphere-bin sampling histogram and Monte Carlo integration against hemisphere quadrature; the point check fails against the prior implementation. Extreme nonfinite or overflowing frames fall back safely. Both native CPU integrators distinguish authored normals in a directional-light render, and LightUSD's bridge and image regression check normal routing and a mixed-normal graph. The native suite and 26 golden images pass; the final frame guard passes focused tests and ASan/UBSan (leak detection disabled). Four focused LightUSD CTests and the bridge pass; the final full configured conformance suite passes 30/30 in 63.65 seconds. General normals for other closure types, retroreflection, generalized layering, external reference images and full OpenPBR parity remain open.


### Full local verification gate — 2026-11-13

`scripts/verify-local.sh` configures the required full conformance inputs, builds LightUSD, runs the LightRT native and Lean-vector suites and 26 golden comparisons, runs the LightUSD MaterialX selection headlessly, runs the full conformance suite headlessly, rejects conformance skips, builds the report pages, and records output under `build/verification.log`. It continues the independent test suites after a test failure and returns failure if any gate fails; LightUSD platform-dependent skips are listed in the log. The full run passes: LightRT replays 1,344 generated vectors with zero failures, all 26 golden images pass, the LightUSD selection reports 19 tests with no failures and three skips (Vulkan cold fallback, the CPU volume fixture, and flake parity), and conformance passes 30/30 without skips. Script failure/skip handling was also exercised with isolated stub commands. The full build exposed a static-library order defect in the scene-safety test, fixed by LightUSD `71abb91d6`; the test passes. It also exposed a stale checkerboard expected value, corrected against the MaterialX node graph in LightUSD `b7de2fcb7`; the focused and broader tests pass. This gate records the current implemented coverage and does not establish the still-open full graph proof, OpenPBR parity, or external reference images.


### Retroreflective conductor closures — 2026-11-13

LightRT `123cb89` and LightUSD `d9323b968` retain the conductor `retroreflective` input per lobe and follow MaterialX genglsl's reflected-view construction for direct response, anisotropic VNDF proposals and the corresponding mixture PDF. The LightUSD CPU bridge carries the flag, and the rotationally averaged environment preview points its filtered lookup along the retroreflective mirror direction. A mixed normal/retroreflection graph checks response against independently constructed transformed-view arguments, a sampled-versus-integrated PDF histogram and Monte Carlo versus hemisphere quadrature; it fails against the previous implementation. Native directional-light renders distinguish ordinary and retroreflective materials on both CPU integrators. The bridge, ASan/UBSan (leak detection disabled), full native tests, 1,344 generated vectors and 26 golden images pass. Full local verification passes: the LightUSD MaterialX selection reports no failures with three platform/fixture skips, and conformance passes 30/30 without skips in 58.75 seconds. The subsequently expanded LightUSD selection includes the bridge: 20 tests, no failures and the same three skips. Preview environment filtering remains approximate; retroreflective dielectric and generalized Schlick closures, general layering, exact anisotropic IBL, external reference images and complete OpenPBR parity remain open.


### Dielectric and generalized Schlick layer throughput — 2026-11-13

LightRT `d0c46a3` and LightUSD `d7c6997c0` calculate reflection/indirect base attenuation for dielectric and generalized Schlick top closures from the MaterialX genglsl GGX directional-albedo fit and energy compensation, including normal-incidence thin-film Fresnel. Their scalar throughput participates in existing mix, add, multiply and nested-layer traversal; reflection-disabled tops leave the reflection base unattenuated. Eight independently recalculated point vectors cover both closure types, with and without film, at normal and oblique views. Graph tests check those vectors, mixed and nested tops, scaled tops and transmission-only reflection behavior; the direct layer check fails against the old evaluator. The LightUSD bridge preserves a film-dependent base-lobe weight. Full verification passes: native suite and 1,344 vectors, 26 golden comparisons, the 20-test LightUSD selection with no failures and three skips, and 31/31 conformance tests in 58.34 seconds. ASan/UBSan pass with leak detection disabled. This establishes the layer coefficient, not full specular parity: the CPU still uses aggregate dielectric and Schlick response and transmission approximations, and a single stored throughput does not model distinct reflection and transmission layer contexts. Unsupported or invalid top parameters retain the prior fallback.

### Independent dielectric and generalized Schlick reflections — 2026-11-13

LightRT `046d86a` and LightUSD `a5b9a93f2` retain up to 32 independent dielectric and generalized Schlick reflection closures, including anisotropic roughness, normals, tangents, RGB weights, retroreflection, tint or Hoffman-Schlick colors/exponent, and thin films. CPU direct evaluation uses the MaterialX genglsl GGX distribution, correlated masking, Fresnel and energy-compensation fit; visible-normal sampling and mixture PDFs cover these lobes alongside conductors. The explicit-reflection path keeps the legacy glass branch transmission-only to avoid duplicating reflection; that transmission model and its interaction with other closures remain approximate. Eight independently computed reflection vectors (24 RGB values) check the two closure types with and without films at two views. Mixed dielectric/Schlick and dielectric/conductor responses, connected RGB weights in both orders, 32/33-lobe overflow, tilted retroreflective frames, sampling histograms, Monte Carlo integration and RT branch weighting are covered; the point-response check fails against the previous evaluator. Both native CPU integrators distinguish the closure types under directional light; LightUSD checks parameter routing and a mixed-closure preview image. The environment preview uses per-lobe Fresnel with rotationally averaged split-sum filtering, not an exact anisotropic or energy-compensated integral. Full verification passes the native suite, 1,344 generated vectors, 26 golden comparisons, the 20-test LightUSD selection with three skips, and 32/32 conformance tests in 58.44 seconds; the tilted-frame regression passed separately afterward. ASan/UBSan pass with leak detection disabled. Complete transmission, general layering, external reference images and OpenPBR parity remain open.

### CPU MaterialX path tracing — 2026-11-13

LightUSD `00af839ee` adds deterministic CPU path tracing for `--mtlx`, evaluating the resolved graph at each sphere hit and writing scene-linear color PFM images. Focused tests check Lambert and emission against analytic values, identical seeded output across worker counts, seed variation, and traversal of both interfaces of a transmissive sphere. LightRT `c93ec00` corrects the legacy glass branch's missing sampling-probability factor; a white-furnace Monte Carlo regression measures the previously biased 0.961 response and verifies the corrected response, and the three affected glass regression images were regenerated. The CPU mode uses a uniform environment and fixed sample counts, does not implement adaptive variance or secondary-ray texture derivatives, and retains approximate transmission and layered-closure behavior. MaterialXView/OSL reference comparisons and full graph and OpenPBR parity remain open. The integrated verification passed the native suite and 1,344 vectors, 26 golden comparisons, the 20-test LightUSD selection with three skips, and 32/32 conformance tests in 58.68 seconds.

### Independent MaterialXView image checks — 2026-11-13

A separately built MaterialXView 1.39.6 now supplies reference captures for a controlled sphere under a uniform environment. The optional `materialxview_image_comparison` CTest checks central-crop linear RMSE and per-channel mean error for Oren–Nayar diffuse, diffuse-only Standard Surface and OpenPBR, constant emission, position-driven emission, 3D noise and a gradient image texture; those seven cases passed at this stage. The subsequent correction below adds three formerly failing specular and USD Preview cases to the passing gate. Details, reproduction, rendering assumptions and the layered-BSDF investigation are in [the validation report](validation/materialxview-2026-11-13.md). Broader textures, other lobes, complete images and OSL references are still unverified.

### OpenPBR coat and layer correction — 2026-11-13

LightRT `dc45d46` and LightUSD `70a202683` replace the legacy incoming-and-outgoing diffuse attenuation with a single view-direction approximation to the top-layer throughput and apply the OpenPBR graph's per-channel coat-darkening ratio to the substrate. The authored `coat_darkening` value now reaches the CPU BSDF through native graph evaluation and the LightUSD bridge. Analytic formula checks, connected-input render checks, a 108-case white-furnace sweep and the existing energy bounds pass; furnace accumulation uses double precision. Four affected native visual baselines were regenerated after independent reference comparisons. Standard Surface and OpenPBR specular reference RMSEs fell from 0.0362/0.0364 to 0.00345/0.00305, and the USD Preview IOR-1 case fell from 0.01974 to 0.00280. At this stage the ten-case MaterialXView gate passed; the three coated cases still exceeded its limits before the subsequent remapping correction. Full local verification passes 1,344 native vectors, 26 native golden comparisons, the LightUSD selection with three skips and 33/33 conformance tests in 68.40 seconds; the additional connected-input render test passed separately afterward. Full coat, transmission, general layering, external OSL and complete OpenPBR parity remain open.

### OpenPBR coat IOR and roughness remaps — 2026-11-13

LightRT `f80fa52` and LightUSD `92e05c2d9` apply OpenPBR's TIR-safe coat-relative IOR and coat-dependent base specular roughness, scoped to OpenPBR materials and routed through both the MaterialX bridge and Tydra conversion. Three independent numeric cases, the graph input-routing tests, the Tydra conversion test, and white-furnace energy checks pass. The new path also guards non-finite coat roughness; its focused native and LightUSD tests pass. Lean models both remaps and proves coat-weight endpoints, relative IOR ≥ 1 for positive IORs, and roughness unit bounds. The `openpbr_structure` tests check the reference graph wiring and constants. Four coated MaterialXView comparisons now pass the same strict numerical limits and join the fourteen-case reference gate; two additional roughness/IOR combinations still exceed the channel-mean limit and remain `--strict-coat` diagnostics. Full local verification before the non-finite guard passed the native suite, 1,344 vectors, 26 golden comparisons, the LightUSD selection with three skips and 33/33 conformance tests in 80.06 seconds. After the guard, focused native and LightUSD tests, Tydra and the fourteen-case reference gate passed again. Broader coated BSDF, transmission, general layering, OSL reference and complete OpenPBR parity remain open.

### Compensated OpenPBR dielectric response — 2026-11-13

LightRT `2c78177` and LightUSD `f0168d96e` use MaterialX dielectric Fresnel, directional throughput and GGX energy compensation for the OpenPBR coat and, for nonmetallic materials without thin film, the dielectric base. The weighted base IOR retains its above/below-one branch, and invalid coat or specular IORs use finite fallbacks. Point responses agree with independently reference-checked dielectric closures for the base and coat, including weighted and zero specular; OpenPBR white-furnace cases and a Monte Carlo sampling-versus-quadrature test pass. The two previously failing coated comparisons now pass: inverted IOR RMSE 0.006099 and high roughness RMSE 0.005594. Weighted and tinted dielectric cases also pass. At this stage the MaterialXView gate covered eighteen cases; two additional metallic cases exceeded its limits before the subsequent metal-mixture correction. Full verification before the invalid-IOR guards passed the native suite, 1,344 vectors, 26 golden comparisons, the LightUSD selection with three skips, and 33/33 conformance tests in 91.75 seconds. After the guards, focused native and LightUSD tests passed; the eighteen-case gate was rerun after the coat-IOR guard. Metallic mixes, thin-film base, transmission, general layering, OSL references and full OpenPBR parity remain open.

### OpenPBR metal/dielectric mixture — 2026-11-13

LightRT `fee41a9` and LightUSD `26cee36b9` evaluate the no-film OpenPBR base as a mixture of its dielectric response and weighted generalized-Schlick metal closure. Point tests compare the specular and full mixture against independently assembled reference-checked closures across metalness values, views and lights; furnace and sampling-versus-quadrature checks include dielectric, mixed and full metal. A zero-thickness film no longer changes the response. LightUSD's CPU parameter path preserves OpenPBR specular weights above one and positive IORs below one, while non-OpenPBR bounds remain unchanged. The original metalness-0.5/1 MaterialXView RMSEs fell from 0.052400/0.016186 to 0.005204/0.004177. Weighted, tinted, uncoated, above-one weight, below-one IOR and zero-thickness film cases pass; the reference gate now has twenty-seven cases. Full verification before the zero-film fix passed 1,344 native vectors, 26 golden comparisons, the LightUSD selection with three skips and 33/33 conformance tests in 70.86 seconds. The final zero-film fix passed native and LightUSD focused tests and the expanded twenty-seven-case reference gate. GPU shaders still clamp the soft specular controls; positive-thickness film, transmission, general layering, OSL reference comparisons and full OpenPBR parity remain open.

### OpenPBR thin film with and without coat — 2026-11-13

LightRT `a8c17e6` and LightUSD `9fec93124` convert OpenPBR's micrometer film thickness to nanometers and evaluate the film-coated dielectric and metallic base closures, including partial film weights. Point comparisons against retained closures, unit-conversion checks, film furnace tests, Tydra and selected LightUSD tests pass. The MaterialXView gate adds twelve positive-film cases: dielectric, mixed and metallic bases at two film weights, each with and without a coat. Their linear RMSEs are 0.002130–0.005643. These comparisons use one film thickness and IOR and a uniform environment; they do not establish general film, transmission or OSL parity. After correcting a stale film-unit fixture (LightUSD `33b049b81`) and refreshing the pearl golden (LightRT `86487c1`), full local verification passes 1,344 vectors, 26/26 goldens, the LightUSD selection with three skips, and 33/33 conformance tests in 129.52 seconds. The OSL reference build remains under investigation.

### First MaterialX OSL path-tracer comparisons — 2026-11-13

MaterialX `9176de82` generated shaders compiled with OSL `9daade09`; its
`testrender` and LightRT `86487c1` were compared on four materials in a uniform
white environment with the existing verification framing. Exposure-fitted,
central-disk sRGB RMSE was 0.007595 for OpenPBR default, 0.012277 for car
paint, 0.030092 for pearl, and 0.012159 for Standard Surface glass. These
controlled, exposure-fitted results do not prove absolute radiance or general
transmission parity. A high-dynamic-range environment exposed zero-PDF divisions in OSL's 2048²
background importance table; at 512² all four raw reference images are finite
and exposure-fitted masked errors range from 0.011373 to 0.033208. The reference
PNG clamps values above one. Optional finite-checked linear EXR comparisons
show substantially larger HDR errors (0.026288 default, 0.792237 car paint,
0.141093 pearl and 0.219629 glass); exposure fitting means they still do not
establish absolute-radiance parity. The reproducible `scripts/osl_image_compare.py` and validation note record this scope.

### Matching OSL pixel filters — 2026-11-13

LightRT `ae2acb3` adds an optional tent pixel filter to its scalar and
wavefront MaterialX renderer paths, with box still the default; `e6427f0`
fixes the standalone CMake test's include paths. Distribution checks, the
full native suite, 26 golden images and wavefront compilation pass. The OSL
comparison defaults to matching tent filters and exposes both sample counts.
For HDR car paint at 16,384 samples, fitted linear RMSE against unmodified OSL
fell from 0.355253 with LightRT's box filter to 0.065473 with its tent filter.
Four-material white and HDR comparisons at 4,096 samples are recorded in the
validation note. Pearl, glass, high-intensity HDR and general material parity
remain unresolved.

The optional pearl control probe shows identical OSL EXRs when film weight is
toggled, with and without subsurface, while LightRT changes. In the tested OSL
revision the MaterialX dielectric implementation registers but does not use
the film parameters. The finding is documented under `issues/osl/`; OSL images
from this reference cannot establish thin-film parity.

### Ranked callers and flattening inputs — 2026-11-13

`evalGraphInputs_total_of_wellRanked` proves that a ranked caller's node inputs
evaluate when the base node semantics are total. A graph-call specialization
proves its inputs evaluate even when the graph-call operation itself is partial,
provided all other caller nodes are ordinary operations. The new port-aware
graph-output theorem derives its dependency region, region closure, caller
closure and successful call-input premise from the ranking. A connected
multi-output regression applies it to a downstream output with value 52.
Namespace and sentinel freshness, declared caller outputs, a supplied ranking,
non-call operations elsewhere, and totality of the ordinary semantics remain
assumptions. This does not prove general nested/multiple-call flattening or
that a typed acyclic graph automatically satisfies semantic totality. The Lean
build, runtime and drift tests, citation and issue-tag gates pass; the axiom
audit checks 1,023 theorems with only allowed foundational axioms.

### Local semantic totality for ranked flattening — 2026-11-13

A strengthened input-evaluation and port-aware flattening theorem requires
total operation semantics only for declared caller nodes whose rank is below
the call's rank. It does not require the base semantics to be total for
undeclared operations, the call itself, or downstream nodes. A regression
uses a semantics whose downstream sink operation is partial for empty input,
proves the local totality premise for the two upstream nodes, and proves the
flattened downstream output is 52. The Lean build, vector drift and regression
tests, and axiom audit pass; the audit checks 1,033 theorems. The modified
partial-sink regression was also checked directly after the suite. This is
still stronger than requiring totality only on reachable, well-typed inputs:
it applies to every argument list and output for each declared lower-ranked
node, including unrelated ones. The other structural and single-call
assumptions remain.

### Reachability-local flattening totality — 2026-11-13

`GraphUpstream` follows resolved caller input connections transitively. For a
well-ranked caller, the new input-evaluation and port-aware graph-output
flattening theorems require total semantics only on actually reachable nodes,
not every lower-ranked node. The reachable set is dependency-closed and
strictly below the call by construction. `Test.GraphReach` proves a concrete
call whose connected output is 7 while an unrelated, lower-ranked node has an
undefined operation. The call input's upstream operations must still be total
for every argument list and output, and ranking, namespace/sentinel
freshness, output declarations and the single-call restriction remain
assumptions. This is not yet a general typed, nested or multi-call proof. The
Lean build, regression and vector checks, citation and issue-tag gates pass;
the axiom audit covers 1,042 theorems with only allowed foundational axioms.

### Demand-specific graph-call semantics — 2026-11-13

`GraphDemand` tracks the exact upstream output ports used by a call, including
transitive dependencies. New input-evaluation and port-aware output
flattening theorems require each demanded port to be defined only for argument
lists actually produced when evaluating that node's inputs. The regression
uses a reachable node that is undefined for an unused output and an unused
argument list, and proves that the connected graph output is still 7. The
premise is stated for any successful evaluation fuel; this does not yet
derive operation validity from MaterialX types. Ranking, name freshness,
output declarations and the single-call restriction remain assumptions. The
Lean build, regression and vector checks, citation and issue-tag gates pass;
the axiom audit checks 1,050 theorems with allowed foundational axioms only.

### Composing validated flattening steps — 2026-11-13

`VerifiedPortFlattenStep` packages an actual port-aware call rewrite with the
existing demand-specific semantic and structural premises.
`VerifiedPortFlattenSequence` proves that any finite sequence of such steps
preserves every named graph-output denotation. `Test.GraphTwoCalls` constructs
two distinct call operations where the second consumes the first's output;
it checks both concrete transformations, establishes each step's premises,
and proves the original graph output is 6 after flattening both calls. The
sequence theorem assumes each step is valid: it does not prove a valid next
step exists for arbitrary graphs, multiple calls sharing one operation name,
or general nested graph implementations. Type-driven semantic validity and
name freshness remain separate obligations. The Lean build, regression and
vector checks, citation and issue-tag gates pass; the axiom audit covers 1,056
theorems with only allowed foundational axioms.

### Repeated instances of one graph-call operation — 2026-11-13

A new same-operation flattening theorem retains the graph-call semantics after
one call is flattened, so other caller nodes may use that operation. It proves
that wrapping the call semantics twice is equivalent when the implementation
body does not recursively invoke the same operation, derives the per-port
route contract, and preserves caller graph-output denotations with the same
semantics before and after the rewrite. The finite-sequence model includes this same-operation step. A regression
constructs a two-step sequence for dependent instances of the same operation,
removes the call-semantic wrapper once no call nodes remain, and proves the
final base-semantics value is 6. The proof
still assumes a nonrecursive body, successful call inputs, a closed upstream
region, name/sentinel freshness, closed caller references and declared graph
outputs. It does not yet derive those premises for arbitrary graphs or prove
general recursive or nested implementations. The Lean build, regression and
vector checks, citation and issue-tag gates pass; the axiom audit covers 1,061
theorems with only allowed foundational axioms.

### OpenPBR Zeltner fuzz layer

LightRT `c317a90` and LightUSD `03f27e1b4` evaluate the OpenPBR fuzz
reflection as Zeltner sheen and apply its directional throughput to the coat,
base reflection, diffuse substrate and transmission. Independent analytic
checks cover three views and paired reflection/transmission samples. Three new
opaque MaterialXView fuzz cases, including fuzz over coat, have linear RMSE
0.001896–0.005294; see the dated validation note. The old evaluator fails the
new layer check. This does not establish fuzzed transmission image parity or
arbitrary multi-lobe layering.

### Ranked same-operation call dependencies

The repeated-call flattening proof now derives its dependency-region closure,
caller closure and successful call inputs from a ranked caller and success of
wrapped operation semantics on demanded inputs. The upstream operations may
include the same graph-call operation. A regression flattens the downstream
call first while its input still depends on an upstream instance, proves the
base semantics cannot evaluate that upstream operation, and preserves the
output value 6. A supplied ranking, demanded semantic success, namespace and
sentinel freshness, nonrecursive implementation body, and declared caller
outputs remain assumptions; this is not an arbitrary typed-graph or nested
flattening theorem.

The six focused Lean/vector/citation/issue gates pass; the axiom audit covers
1,064 theorems and permits only the listed Lean foundations. Report pages
build successfully.

### Output agreement across verified flattening orders

The finite-sequence model now proves output-denotation agreement for any two
independently verified sequences from the same starting state, and combines
sequence preservation with removal of an unused graph-call wrapper. A
regression flattens two dependent same-operation calls in the reverse order,
removes the wrapper, and proves the result is 6; for this specific graph its
final node and output lists also equal those produced by the forward order.
The theorem assumes the sequences are valid and does not prove arbitrary
orders are valid, terminate, or produce structurally identical graphs.

The focused Lean build, runtime test, vector drift, citation and issue gates
pass. A separately rerun axiom audit passes over 1,066 theorems using the
allowed Lean foundations; the earlier combined test process did not complete.

### Node declaration order

`MtlxSpec/GraphOrder.lean` proves that permuting node declarations preserves
lookup, finite-fuel evaluation and named-output denotation when declarations
with the same name are identical; ordinary unique node names imply that
condition. It also preserves a supplied `WellRanked` ranking and proves equal
successful results for ranked nodes when operation semantics are total. The
regression reverses the declaration order of a dependency graph and shows why
distinct duplicate-name declarations violate the claim. The theorem concerns
the existing recursive evaluator's declaration order, not arbitrary execution
schedules; typed-operation totality and deriving a ranking remain open.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,076 theorems across 15 modules using only the allowed Lean
foundations; report pages build successfully.

### Typed input preservation and demanded progress

The new `GraphTyping` model connects `Val.hasType` with resolved operation
input/output signatures and first-match node/input lookup. Successful source
and input evaluation preserves declared types and input-name order. For a
ranked caller, sound operation results and shape-aware typed progress on
actually demanded ports imply successful input evaluation; the same conditions
can justify a repeated-call flattening step. A regression uses an identity
operation that is undefined for boolean and missing inputs, proves the typed
connected graph succeeds, and rejects a boolean literal wired to a float port.
The signature table and operation contracts are assumptions, and they have not
been proven for the complete MaterialX library. Ranking, freshness,
nonrecursive implementation bodies, and arbitrary typed/nested flattening
remain open.

All six focused Lean, vector, citation and issue gates pass. The axiom audit
covers 1,096 theorems across 16 modules using the allowed Lean foundations;
the final interface and mismatched-connection regressions were also rechecked
in the Lean test executable. Report pages build successfully.

### Resolved nodedef typing

The typed graph signatures now have an extraction from the actual nodedef
library, including inherited inputs and outputs. The proofs establish that
constructed first-match input lookup matches nodedef-port lookup, that
reference resolution selects a library member, and that literals and
defaults produced by the graph builder have their resolved port type when
same-named nodedefs are unambiguous. A regression exercises authored and
inherited default float-add inputs and outputs, and proves the modeled
float-add evaluator progresses for arbitrary properly named, typed rational
inputs and that every successful modeled float-add result is a float. Connection/interface consistency, nodedef-name uniqueness for
arbitrary input libraries, and contracts for the rest of the standard library
remain open.

All six focused Lean, vector, citation and issue gates pass. The axiom audit
covers 1,147 theorems across 17 modules using only the allowed Lean
foundations; the report pages build successfully.

### Connected float-add graph contracts

The actual `stdSem` float-add dispatch now has reusable soundness and
typed-input progress theorems, including inherited resolved definitions.
A library and graph restricted to this subset satisfy the graph-level
operation contracts. Constructed graph inputs are typed when nonliteral node
and interface connections are compatible; literal typing follows from the
builder. A two-node constructed graph proves these contracts, preserves an
upstream float connection and evaluates to 2. The general input-totality
result still requires connection compatibility, a ranking and declared
demanded outputs. Other standard-node contracts and full library coverage
remain open.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,158 theorems in 17 modules with only the allowed Lean foundations;
report pages build successfully.

### Typed scalar binary-node subset

The modeled float add, subtract, multiply, divide, modulo, min and max nodes
now share exact-rational dispatch, result-type soundness and shape-aware typed
progress proofs through `stdSem`. Library and graph contracts follow from
resolved nodedefs and active output ports. A constructed mixed add-to-multiply
graph proves its connection typing, operation contracts and ranked input
success, and evaluates `(2 + 0) × 3` to 6. These results concern the modeled
rational semantics; independent renderer and zero-divisor parity are not
established by these proofs. Other standard nodes, types, arbitrary connection
validation and automatic ranking remain open.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,209 theorems in 18 modules using only the allowed Lean foundations;
report pages build successfully.

### Computable graph input type checking

`GraphTypeCheck` adds a Boolean checker for resolved literal, interface and
node-output input types. The checker is sound for the first-match graph typing
predicate and complete under unambiguous node and unique input names. It also
establishes that demanded node-output ports are declared. Combined with the
proven scalar-binary operation subset and a supplied ranking, an accepted graph
has a correctly typed value for any declared root output. Regressions cover a
constructed mixed add/multiply graph and rejected bad literals, missing nodes
or ports, invalid interfaces and shadowed duplicate bindings. The checker
examines every stored binding and is stricter than first-match typing when
names are duplicated. It is part of the Lean model; required inputs, output
connections, cycles, operation support and broader type semantics remain
separate checks or open work.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,246 theorems in 19 modules using only the allowed Lean foundations;
report pages build successfully.

### Computable ranking checks and bounded discovery

`GraphRankCheck` proves a Boolean checker is equivalent to the model's
`WellRanked` predicate for a supplied rank, and that accepted ranks exclude
dependency cycles. A bounded iterative relaxation procedure returns a
candidate only after checking it; successful discovery is therefore sound.
The checker and discovered rank discharge ranking obligations in the
float-binary node-totality and repeated-call flattening results. Regressions
cover a reverse-declaration-order chain, mixed operations, self/mutual cycles,
missing nodes, and bound/unbound interfaces. Completeness of discovery for all
acyclic graphs is not yet proved, so failure does not establish a cycle. This
is a Lean model procedure, not a new runtime implementation.

All six focused Lean, vector, citation and issue checks pass after rerunning a
regression that was edited during the initial build. The final axiom audit
covers 1,263 theorems in 20 modules using only the allowed Lean foundations;
report pages build successfully.

### Checked graph outputs

`GraphOutputCheck` validates stored graph-output sources against named type
declarations, and derives declarations from a chosen nodedef including
inherited ports. For the modeled float-binary subset, checked inputs and
outputs and successful rank discovery imply a unique correctly typed value for
a selected output. The checker also supplies an output-declaration premise for
repeated-call flattening. Regression proofs exercise node, literal and
interface outputs, inherited declarations and invalid sources. It checks all
stored outputs, including duplicates. A separate coverage check requires each
declared name to resolve to an output and yields unique typed denotation for
every resolved declaration under the same float-binary assumptions. Neither
check establishes that the graph implements the chosen nodedef.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,277 theorems in 21 modules using only the allowed Lean foundations;
report pages build successfully.

### Declared output coverage

`GraphOutputCheck` now checks that every declared output name selects an
output. With source typing, discovered ranking and the modeled float-binary
contracts, it proves that every resolved declaration has a unique correctly
typed denotation without a separate output-existence premise. Regressions
cover missing and complete interfaces and nodedef-derived declarations.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,283 theorems in 21 modules using only allowed Lean foundations; report
pages build successfully.

### Typed outputs under declaration permutation

For the modeled float-binary subset, output coverage, source type checks and
successful rank discovery imply every resolved declaration has one correctly
typed denotation shared by any permutation of unambiguous node declarations.
A mixed graph regression checks the reversed order and result 6. This is
recursive-evaluator declaration-order invariance; arbitrary execution
schedules and completeness of rank discovery are not proved.

All six focused Lean, vector, citation and issue checks pass; the axiom audit
covers 1,284 theorems in 21 modules with allowed foundations, and report pages
build successfully.

### Fuzzed-transmission reference probe

The optional OSL comparison now includes matched fuzz-on/off rough-glass
cases with and without coat, and reports both exposure-fitted image error and
unfitted linear fuzz-toggle differences. At 1,024 samples the four fitted
linear RMSEs range from 0.172384 to 0.289754; unfuzzed controls also disagree
substantially. Sampling sensitivity and existing transmission differences
prevent isolating fuzz parity. See [the OSL report](validation/osl-2026-11-13.md#fuzz-over-rough-transmission).

At 4,096 samples the four OSL fuzzed-transmission fitted linear RMSEs were
0.225202, 0.107556, 0.191842 and 0.182188 (respectively fuzz off/on without
and with coat). The result remains diagnostic, with substantial changes from
1,024 samples in some cases. The probe can now skip unrelated example renders.

### Rough glass white-furnace sampling

LightRT `efb9944` adds a deterministic Monte Carlo white-furnace regression for
OpenPBR glass on both interface sides, three view cosines and three
roughnesses. It includes rejected samples in the estimate, checks finite
nonnegative throughput and a numerical energy bound, and requires the smooth
interface to retain near-unit energy. The full LightRT native test suite
passes. This is a stochastic numerical check of an isolated interface, not an
analytic hemispherical proof or a resolution of the OSL image discrepancy.

### OpenPBR visible-normal base reflection

LightRT `fe231e6` and LightUSD `b7a33491f` sample OpenPBR base reflection with
GGX visible normals and the matching PDF. In a deterministic grazing interior
rough-glass furnace case, the maximum sample throughput fell from 79.1685 to
11.8507 while mean energy remained near 0.884. The new regression fails the
previous sampler; the native suite and 26 golden checks pass, as does the
LightUSD MaterialX selection with two skips. A repeated OSL comparison remains
noisy and does not establish image-parity improvement.

The full integrated verification subsequently passed all 33 conformance tests,
including MaterialXView, and the LightUSD selection passed with three skips
(volume CPU, Vulkan cold fallback and flake parity). Report pages built.

### Rough transmission environment MIS

LightRT `3fcc2c0` and LightUSD `913d992f5` expose rough OpenPBR transmission
to BSDF evaluation, environment next-event estimation and MIS with a matched
visible-normal refraction PDF. Smooth and effectively IOR-one transmission
retain delta handling. Regression checks independently reconstruct the
refraction Jacobian on both sides, compare sample and evaluated PDFs and
weights, and cover the IOR-one case. Native tests, 1,344 Lean vectors and
26 golden checks pass; the focused LightUSD selection passes with two skips.
A controlled OSL image comparison changed little, so transmission parity
remains open.

Full integrated verification passed all 33 conformance checks, including
MaterialXView, and the 20-test LightUSD selection with three skips (volume CPU,
Vulkan cold fallback and flake parity). Report pages built successfully.

### Computed dependency-first graph order

Successful rank discovery now yields a rank-sorted node list. Lean proves it
is a permutation and that every stored input edge and every first-match
transitive dependency points earlier in that list. A reverse-declared chain
checks the concrete computed ordering; cycle and missing-node cases are
rejected. Discovery completeness and an iterative topological evaluator remain
open; this is a Lean model procedure.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,290 theorems in 21 modules with allowed foundations; report pages build.

### Boolean conditional outputs

The Lean model, LightRT `3d3db05`, and LightUSD `6ed4bfc9f` now evaluate
boolean-output `ifgreater`, `ifgreatereq` and `ifequal` as the comparison
predicate, consistent with their nodedefs and generated GLSL. LightUSD also
uses exact float equality for `ifequal`. Seven appended vectors cover true,
false and boundary cases without renumbering existing vectors. The updated
vector suite finds ten failures in the previous LightRT evaluator and passes
all 1,351 cases after the fix. Tydra tests cover integer, boolean and adjacent
binary32 comparisons. The reference integer-to-boolean graph now agrees for
both samples, increasing the nodegraph comparison to 182 agreements, 16
allowlisted differences and 20 undefined graph evaluations; the gate ratchets
both agreement and undefined counts. Native tests, 26 golden comparisons and
the LightUSD selection pass, with three LightUSD skips.

The complete integrated run passed 33/33 conformance checks including
MaterialXView, and the 20-test LightUSD selection with three skips (volume CPU,
Vulkan cold fallback and flake parity). The new maximum-undefined gate was
also checked with a deliberately too-low limit and rejected it. Report pages
built successfully.

### Typed constructor and coverage accounting

The Lean `mkVal` constructor now returns aggregate values only for declared
fixed-size numeric aggregate types. `mkVal_hasType` proves every successful
result has the declared type. The earlier constructor incorrectly encoded
unsupported `surfaceshader` outputs as one-channel aggregates; 16 generated
rows are now explicitly unmodeled. The nodegraph gate distinguishes four
undefined graph evaluations from 176 unmodeled formulas and bounds both
counts. LightRT `b92dfd6` reports rows without expected values separately:
1,295 of 1,351 rows have comparisons, and 56 do not. The change corrects
coverage accounting; it does not implement surface-shader conversion.

The integrated verification passed all 33 conformance checks including
MaterialXView, all 26 golden images and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,293 theorems; a negative control confirmed the unmodeled
formula limit rejects a lower threshold. Report pages built successfully.

### Rational line-node classification

The Lean model now evaluates the MaterialX `line` node over rational inputs
by comparing squared point-to-segment distance, including negative radius and
the existing small-segment fallback. The real model proves its square-root
comparison equivalent to the squared expression. Four new exact vectors pass
in LightRT `9858811`; LightUSD `c4906741c` checks boundary and negative-radius
cases in Tydra. Both reference crosshatch graph samples now evaluate and agree
with the direct formula, giving 184 agreements, 16 allowlisted differences,
four undefined graph evaluations and 174 unmodeled formulas. The line graph
itself still needs the real-valued `distance` primitive, and the fallback is
the existing native-model convention, not proof of degenerate reference
nodegraph parity.

Full integrated verification passed all 33 conformance tests including
MaterialXView, 26 golden comparisons, and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,298 theorems; report pages built successfully.

### Rational-to-real line equivalence

The factored rational and real line projections now have a coercion theorem,
and `lineQ_matches_real` proves that rational line classification agrees with
the existing real model for every rational input, including negative radii
and both sides of the small-segment threshold. Exact threshold regressions
check the fallback and the projected branch. This equivalence concerns the
models' shared fallback; floating-point and degenerate shipped-graph parity
remain separate questions.

All seven focused Lean, vector, nodegraph, citation and issue checks passed.
The axiom audit covered 1,304 theorems in 21 modules; report pages built.

### Negative crosshatch thickness

The rational crosshatch model and LightUSD `d12b057ac` now return black for
negative thickness, matching the line nodes in the shipped crosshatch graph.
A Lean theorem covers all negative rational thicknesses. Two exact and two
approximate vectors exercise regular and staggered cases; the previous Tydra
evaluator fails the new vector and the fixed version passes. LightRT
`728e2fa` already handled the sign and replays the vectors. A new comparison
against the actual shipped graph at a negative thickness raises the nodegraph
gate to 185 agreements.

Full integrated verification passed all 33 conformance tests including
MaterialXView, all 26 golden comparisons, and the 20-test LightUSD selection
with three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,305 theorems; report pages built successfully.

### Circle and tiled-circles models

The rational model now evaluates circle and regular/staggered tiled-circles
nodes; `circleQ_matches_real` proves the circle classifier agrees with the
real model for all rational inputs. The shipped circle and tiled-circles graphs
add four sample agreements, bringing the gate to 189 agreements and 170
unmodeled formulas. LightUSD `41343ab37` adds tiled-circles constant folding;
LightRT `b1e2728` replays the generated vectors. Six exact and six approximate
cases cover regular and staggered layouts, negative UVs and signed size; the
previous Tydra evaluator rejects the new vectors. These selected samples do
not establish general binary32 or boundary parity.

Full integrated verification passed all 33 conformance tests including
MaterialXView, 26 golden comparisons and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,312 theorems; report pages built successfully.

### Cloverleaf and tiled-cloverleaf models

The rational evaluator now models cloverleafs as four circle tests and their
regular/staggered tiled graph. Four new shipped-graph sample evaluations agree,
raising the gate to 193 agreements and reducing unmodeled formulas to 166.
LightUSD `bda9c8edd` folds both nodes; LightRT `c70df0a` replays the shared
vectors. Nine exact and nine approximate cases cover both nodes, regular and
staggered layouts, negative UVs and signed size. The previous Tydra evaluator
rejects the cloverleaf regression. These are selected comparisons, not a
general binary32 boundary-parity claim.

Full integrated verification passed all 33 conformance checks including
MaterialXView, 26 goldens and the 20-test LightUSD selection with three skips
(volume CPU, Vulkan cold fallback and flake parity). The axiom audit covered
1,317 theorems; report pages built successfully.

### Tiled-hexagon model

The rational evaluator models regular and staggered tiled hexagons using the
existing `hexagonFactorQ` model. Both shipped tiled-hexagon graph samples agree,
raising the nodegraph gate to 195 agreements and reducing unmodeled formulas to
164. LightUSD `e3661aaad` folds the node, and LightRT `992d5d5` replays six
exact and six approximate cases with regular/staggered layouts, negative UVs
and signed size. The previous Tydra evaluator rejects the new node. This
reuses the modeled hexagon convention for negative square roots (LEAN-208);
it does not prove binary32 boundary or general hexagon reference parity.

Full integrated verification passed all 33 conformance checks including
MaterialXView, 26 goldens and the 20-test LightUSD selection with three skips
(volume CPU, Vulkan cold fallback and flake parity). The axiom audit covered
1,319 theorems; report pages built successfully.

### Exact rational square roots and distance

The rational evaluator now supports scalar `sqrt` and vector `distance` when
the result is exactly rational. The checked constructor returns a value only
after verifying it is nonnegative and squares to its input; Lean proves this
soundness and agreement with the real square root. Negative and irrational
roots remain undefined; completeness for all rational squares is proved.
One shipped line graph sample now agrees; its other sample and both hexagon
samples still require non-rational roots. Four appended exact vectors replay
in LightRT `27a3bbb`. This is a partial exact model, not general real-valued
graph evaluation or a proof of binary32 behavior.

Full integrated verification passed all 33 conformance tests including
MaterialXView, 26 golden comparisons and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,327 theorems; report pages built successfully.

### Complete exact rational-square discovery

`sqrtQExact` now uses Mathlib's rational square-root construction and proves
success exactly when a rational square root exists. Failure is likewise
characterized, and taking the root of any rational square returns its absolute
value. The existing soundness and real-square-root agreement remain in force.
This does not supply irrational values to graph evaluation or model IEEE NaN
semantics.

All seven focused Lean, vector, nodegraph, citation and issue checks passed.
The axiom audit covered 1,329 theorems in 21 modules; report pages built.

### Real-valued line graph model

A hand-constructed line graph now has noncomputable real-valued operation
semantics. Lean proves its result agrees with `lineR` when the squared segment
length exceeds `1e-12`, and checks a graph evaluation whose distance is
`√2`. This establishes a semantic example beyond exact rational roots; it
does not translate the XML graph, evaluate general real-valued graphs
computably, cover the short-segment fallback, or model floating-point behavior.

The real line graph uses the MaterialX node and port names. The
`real_line_structure` gate compares its transcription against the vendored
`NG_line_float` XML, including node and port types, connections, literal
values, output and clamp bounds. This is a structural drift check; it does not
prove the semantics of the XML parser or automatically translate the graph.

### Exact radical intermediates in document graphs

The nodegraph checker now retries an undefined rational evaluation with an
exact symbolic square root of a nonnegative rational. Scalar `sqrt` and vector
`distance` can produce this value, and float `ifgreater` can compare it with
a rational; Lean proves that comparison agrees with the real square root,
including negative comparison values and equality boundaries. The checker
uses the graph built from the MaterialX document and reports agreement only
when the final result is an exact ordinary value. All three formerly undefined
samples (one line and two hexagon) now agree: 199 agreements, 16 allowlisted
differences, zero undefined graphs and 164 unmodelled formulas.

This is a partial symbolic evaluator, not a general real or IEEE floating-point
evaluator. Other operations on irrational intermediate values and negative
square-root behavior remain unsupported.

### Symbolic conditional comparisons

The partial radical evaluator now compares rational and square-root scalars
in either order and compares two square roots. Lean proves each successful
comparison agrees with real ordering, including negative radicands under
Lean's real-square-root convention. The three MaterialX conditional operators
`ifgreater`, `ifgreatereq` and `ifequal` can use these values, with output-type
checks and support for passing a radical through a selected float branch.
Tests cover two irrational roots in an evaluated graph, equality, reversed
operands, boolean outputs, and rejected mismatched branch types. This remains
a partial evaluator; irrational arithmetic and IEEE behavior are not modeled.

### Ramp UV bounds

MaterialX's ramp4 reference graph clamps texture coordinates to the unit
square; its ramplr and ramptb GLSL implementations also clamp their relevant
coordinate. The rational and real models now apply that clamp, and Lean proves
ramplr and ramptb saturate outside their endpoints. LightUSD's Tydra constant
folder previously extrapolated; it now clamps like LightRT and the references.
Eight exact and eight approximate shared vectors cover both sides, mixed
coordinates and color3. The old Tydra evaluator fails the new vector test.
The shipped ramp4 graphs add twelve agreements: 211 agree, 16 allowlisted
differences, zero undefined and 152 unmodeled formulas.

Full integrated verification passed all 35 conformance tests, including
MaterialXView; LightRT passed 1,421 vectors and 26 golden comparisons. The
20-test LightUSD MaterialX selection had no failures and three skips. The
separate Tydra regression passed after demonstrating failure before the fix.
The axiom audit covered 1,391 theorems; report pages built successfully.

### MaterialX range semantics

The prior model and both native evaluators clamped the normalized input and
raised it to `gamma`. The shipped MaterialX `NG_range` graph instead applies
signed power with exponent `1 / gamma`, remaps the result, and clamps between
the sorted output bounds only when `doclamp` is true. The Lean real model,
LightRT evaluator and Tydra constant folder now follow this structure; LightRT
also handles per-channel bounds and gamma. An omitted `doclamp` defaults to
false, while Tydra rejects an unresolved authored connection.

Two previously incorrect expected vectors were corrected and six boundary,
gamma, clamp and color cases were added. Both native implementations failed
the new vectors before the fix. These tests do not establish IEEE behavior for
zero input spans, zero gamma, NaNs or infinities; Lean uses total real division.

LightRT `df64395` and LightUSD `66e594046` passed the full native suite,
1,427 vectors and 26 golden comparisons. Tydra passed its focused test after
the old implementation failed the corrected vectors. Two new MaterialXView
comparisons passed (linear RMSE 0.001921 for reciprocal gamma and 0.001771 for
clamping). Full conformance passed 35/35 tests; the 20-test LightUSD selection
had no failures and three skips, and the axiom audit covered 1,391 theorems.

### Trianglewave and reflection graphs

Exact rational models now cover `trianglewave` and three-dimensional `reflect`.
Lean proves both agree with their real counterparts for every rational input,
and proves real reflection is involutive for a unit normal. The reference
checker adds four shipped graph agreements, for 215 agreements, 16 allowlisted
differences, zero undefined graphs and 148 unmodeled formulas. Seven exact and
seven approximate vectors cover waveform periodicity, negative values, and
reflection with non-unit normals. This does not establish binary32 parity for
all inputs.

The focused Tydra test, LightRT's 1,441-vector replay, and all ten selected
Lean, nodegraph, native vector and copy checks passed. The axiom audit covered
1,399 theorems in 23 modules; report pages built successfully.

### MaterialX place2d operation orders

The shipped `NG_place2d_vector2` graph subtracts the offset and implements SRT
and TRS orderings; the previous LightRT and Tydra evaluators added the offset
and ignored `operationorder`. They now follow the graph, including its clockwise
rotation. Standalone `rotate2d` retains the specification-text convention;
`LEAN-205` documents the difference, and `place2dRefR_eq_neg` relates the two
real models. An omitted order defaults to zero and an unresolved authored order
is rejected by Tydra. The existing native zero-scale fallback remains; this is
not a claim about the reference graph's nonfinite zero-division behavior.

Two old expected vectors were corrected and six cases added for both orders,
nonuniform scales, rotation, offsets and out-of-range selectors. Both original
native evaluators failed the corrected vectors.

LightRT `adaf32c` and LightUSD `0ec3e4639` pass 1,447 native vectors and
the focused Tydra test. Both added MaterialXView cases pass: linear RMSE
0.001934 for SRT and 0.001393 for TRS. Full integrated verification passed
35/35 conformance tests, 26 goldens and the 20-test LightUSD selection with
three skips; the axiom audit covered 1,403 theorems in 23 modules.

### MaterialX colorcorrect

The reference `NG_colorcorrect_color3` graph uses the saturate node's ACEScg
luma defaults; LightRT previously used Rec.709 coefficients. LightRT now uses
the graph defaults and its unguarded reciprocal gamma, and Tydra supports
constant folding for color3/color4, preserving alpha and rejecting unresolved
authored controls. The Lean model covers the per-channel post-hue adjustment
chain and proves its neutral controls preserve the input. It does not yet prove
full HSV graph equivalence or IEEE behavior at zero gamma and nonfinite values.

Eight approximate vectors cover saturation, hue wrapping, gamma, adjustment
ordering, alpha and omitted input defaults. A pre-fix MaterialXView saturation comparison had linear
RMSE 0.019702; after the correction it is 0.000166. A mixed-control reference
comparison passes at 0.001543.

LightRT `bda215a` and LightUSD `6e8786e26` pass 1,455 shared vectors and the
focused Tydra suite, including omitted defaults. Full verification passed all
35 conformance tests, 26 goldens and the LightUSD selection with three skips;
the axiom audit covered 1,409 theorems in 23 modules.

### Exact powers, range and colorcorrect graphs

The rational evaluator now handles power on nonnegative bases with integral
exponents, excluding zero to a nonpositive exponent; signed power, range and
colorcorrect use that partial operation. Zero input spans and zero gamma remain
undefined in this model. Lean proves any returned power embeds into the
corresponding real integer power. Six new exact vectors replay in LightRT.

The shipped graph checker now evaluates six scalar-gamma range samples and
both colorcorrect samples that were previously unmodeled. Three added cases
exercise gamma 0.5 and nonzero colorcorrect exposure. It reports 226
agreements, 16 allowlisted differences, zero undefined graphs and 140
unmodeled formulas. This is still a partial exact model; fractional exponents,
negative power bases and IEEE exceptional behavior are not generally modeled.

The three added half-gamma cases are individually required by the graph gate;
a negative control that removed one was rejected. All ten focused Lean,
nodegraph, vector and native-copy checks passed, and the individually required
case gate passed after its reporting change. Report pages built successfully.

### Exact rational powers

`powQExact` now accepts any rational exponent when the nonnegative rational
root required by its denominator exists, while retaining the undefined zero to
nonpositive-power case. The root search verifies its candidate; Lean proves
both completeness for nonnegative rational nth roots and agreement of every
returned power with real exponentiation. A proved integer-root shortcut avoids
searching when the root degree exceeds the input's bit length. Irrational
results, negative bases and IEEE exceptional behavior remain outside the model.

Three individually required shipped-graph cases now exercise exact square-root
powers in scalar range and colorcorrect. The gate reports 229 agreements,
16 allowlisted differences, zero undefined graphs and 140 unmodeled formulas.
Six exact fractional-power vectors replay in LightRT.

All ten focused Lean, nodegraph, native-vector and copy checks passed;
LightRT replayed 1,467 vectors. The axiom audit covered 1,420 theorems in
23 modules; report pages built successfully.

### Rank discovery completeness with a supplied witness

`GraphRankComplete` proves that iterative rank discovery succeeds for every
graph with unambiguous node declarations and an existing `WellRanked` witness.
It compresses arbitrary natural-number ranks to a graph-size bound and proves
relaxation has stabilized by the time discovery checks its candidate. Thus,
under unambiguous declarations, success is equivalent to the existence of a
valid rank. Regression cases cover large sparse ranks and a shadowed duplicate
whose valid rank discovery cannot recover. This does not yet prove that every
acyclic graph with valid sources has a ranking, nor general graph flattening.

### Acyclic graphs admit a discovered rank and order

`GraphAcyclic` constructs a mathematical rank by counting distinct declared
upstream node names. For graphs with unambiguous node declarations and bound
sources, no dependency cycles implies that this rank satisfies `WellRanked`.
Combining this with discovery soundness and completeness proves that discovery
succeeds exactly when sources are bound and dependency paths are acyclic. The
executable ordering procedure also succeeds under those conditions. The rank
construction is a proof device; the executable algorithm remains the bounded
relaxation and checker. General graph flattening remains open.

### Constructive flattening namespaces

`GraphFresh` constructs copied node names and a missing-source sentinel fresh
from every caller declaration, with an injective copy mapping. Combined with
the acyclicity ranking theorem, a verified repeated-operation flattening step
no longer needs separately supplied rank, namespace-injectivity or freshness
witnesses. Its operation-totality, nonrecursive-body and output-reference
conditions remain explicit; arbitrary flattening sequences and native parity
are not yet proved.

### Checked single-step graph flattening

`GraphFlattenCheck` adds a computable constructor that selects a caller node,
checks caller input/output types and rank discovery, rejects a body containing
the same operation (including shadowed declarations), and constructs a fresh
renaming and rewritten outputs. Under explicit semantic soundness and demanded
progress contracts, its result preserves every named output. Tests cover a
successful construction and rejection of missing calls, recursive bodies and
invalid caller outputs. The procedure trusts the supplied resolved body and
interface mapping; it does not validate body typing, prove arbitrary sequences,
or establish native flattening parity.

### Flattening body binding checks

`GraphBodyCheck` adds an optional stricter flattening entry point that rejects
missing body-node references, missing interface mappings or call inputs, and
cycles in body dependencies. Lean proves that accepted stored body sources
are routable and no first-match body cycle exists; successful construction
also satisfies the previously proved single-step preservation theorem under
its semantic contracts. This conservative check requires explicit mappings,
even for potential fallback bindings. Body output-port validity and types,
implementation resolution, multi-step flattening and native parity remain open.

### Typed flattening body connections

`GraphBodyTyping` checks every stored body input and output against resolved
operation signatures, including mapped interfaces and their caller sources.
The checked constructor composes this with prior body binding, cycle, caller
type and ranking checks. Lean reflects the Boolean result into explicit mapped
source typing facts; tests reject wrong literal types, unknown inputs, missing
source or call output ports, and invalid mappings. Required input and output
coverage, implementation resolution, semantic contracts, arbitrary sequences
and native parity remain separate work.

### Flattening interface coverage

`GraphCoverage` checks that every caller and body node resolves to a nodedef
and binds every active input, including inherited or defaulted inputs, and that
every active output of the selected call definition has a body output. Lean
proves the input coverage characterization and output lookup guarantee, and
the constructor composes the earlier source, type and cycle checks. The input
check assumes defaults have already been expanded into resolved graph bindings.
Tests cover unknown nodedefs, missing default and inherited bindings, inherited
outputs, and valid/invalid checked steps. Implementation selection, cyclic
inheritance handling, semantic contracts, arbitrary sequences and native parity
remain open.

### Document-selected direct graph implementations

`GraphImplementation` selects a unique untargeted direct nodegraph by exact
resolved nodedef name, builds its nodes and supported outputs, derives identity
interface mappings, and invokes the checked flattening constructor. It rejects
ambiguous candidates, unbuilt recognized nodes and unsupported output forms.
A document-shaped regression exercises selection through flattening. The result
is a subset: target/namespace resolution, linked implementation elements,
unsupported document inputs, full document-builder fidelity, operation semantic
contracts, arbitrary sequences and native parity remain open.

### Direct graph adapter input guards

The direct document-to-flattening adapter now rejects channel selectors,
nodegraph input references, conflicting input source attributes, duplicate
inputs and authored inputs absent from the resolved nodedef before invoking
the existing builder. It also rejects output channel selectors. Regressions
exercise the earlier silent-discard cases and a full rejected flattening call.
These are conservative guards rather than implementations of the unsupported
MaterialX forms; other document interpretation and parity gaps remain open.

### Vendored direct-graph coverage gate

`direct_graph_corpus` exercises the actual document-selected checked-flattening
entry point over the vendored standard library using nodedef default values.
The current ratchet requires 208 selected graphs, 207 built graphs and 146
structurally accepted calls, including three individually named graphs. These
counts measure this adapter subset and do not establish semantic contracts,
output equivalence or native renderer parity. Inputs without usable defaults
are not counted as accepted calls.

### Sampled output preservation for vendored graphs

The direct-graph corpus gate now evaluates each accepted graph output before
and after flattening with nodedef-default inputs and the Lean standard-node
evaluator. It reports 136 equal values, no unequal or one-sided undefined
results, and 21 outputs undefined on both sides. Three named graphs must each
produce a matching value. This is a sampled model comparison: mutually undefined
outputs are not counted as agreements, and the gate does not prove general
operation contracts, non-default inputs, floating-point behavior or native parity.

### Non-default flattened graph samples

The direct-graph corpus gate now also evaluates two synthetic input sets per
resolvable graph. It reports 319 additional equal outputs, 117 mutually
undefined outputs, and no mismatches or one-sided undefined outputs across
all samples; named ramp, mincomponent and smoothstep graphs must match under
both synthetic sets. Unsupported sample types use their nodedef defaults.
These tests exercise sampled Lean evaluation, not complete semantic or native
renderer parity.

### Exact rational vector magnitude

The standard-node evaluator now handles vector2/3/4 magnitude when the squared
norm has an exact rational square root. Lean proves the returned rational
agrees with the real-valued magnitude model; irrational roots remain undefined
in this evaluator. Tests cover 3-4-5 and 2-3-6 vectors, zero, irrational roots
and malformed shapes. The default-valued direct-graph gate gains the three
vendored distance graphs: 139 equal outputs and 18 mutually undefined, with no
mismatches or one-sided failures. Synthetic counts remain 319 equal and 117
mutually undefined. This does not establish floating-point or native parity.

### Symbolic magnitude in flattened graphs

The symbolic evaluator now represents irrational vector magnitude as the square
root of an exact rational squared norm; Lean proves this root denotes the real
vector magnitude. The vendored graph gate uses the symbolic evaluator only when
the rational evaluator is undefined on both sides. Seven previously undefined
comparisons now agree symbolically: both synthetic cases for each distance
graph and one line case. Synthetic mutually undefined comparisons fall from
117 to 110, with no symbolic mismatches. The symbolic evaluator remains
partial and this is sampled model evidence, not IEEE or native parity.

### Connected-caller graph corpus

The direct graph corpus gate also replaces the first float literal of synthetic
callers with an upstream add-node connection and flattens the resulting
reverse-declared caller. It accepts 108 graph cases: 71 outputs agree before
and after flattening, 37 are undefined on both sides, and none mismatch. The
gate requires individual ramp4, line and switch cases and treats failed caller
input evaluation as a failure. This is sampled Lean-model evidence, not a proof
of general connected-graph or native parity.

### Downstream consumers in the graph corpus

The connected-caller corpus also routes float-valued call outputs into a
downstream add node and compares its value after flattening. Nineteen cases
pass the structural checks: 11 output values match, eight are undefined on
both sides, and none mismatch. Ramp4, line and switch are individually gated.
The baseline evaluates the original graph body and then the consumer; this is
sampled Lean-model evidence, not a general proof or native comparison.

### Authored type checks in direct graph adapter

The direct document adapter now checks each node's authored type against its
resolved nodedef, each authored input type against the resolved active input,
and each graph output type against its call nodedef's active output. It also
rejects duplicate graph output names. The regression tests failed against the
previous adapter and pass with these checks; the vendored corpus counts remain
unchanged. Explicit nodedef selection retains the model's existing behavior
even when an element category differs from its named definition. This is a
conservative direct-graph subset, not complete document validation.

### Linked nodegraph implementations

`GraphLinkedImplementation` selects a unique untargeted direct nodegraph or
a top-level `<implementation>` that links to a unique untargeted nodegraph,
then delegates to the checked flattening constructor. Lean proves that a
successful selection has one candidate and that successful construction uses
the selected body and existing checks. Tests cover linked construction, missing
links, duplicate implementations and graphs, direct/linked ambiguity and
targeted elements. The corpus gate also resolves the two vendored standard
surface definitions to their shared graph; it does not flatten or evaluate
that body. Namespace and target resolution, full implementation selection,
semantic contracts and native parity remain open.

### Native literal and unconnected graph outputs

LightUSD now accepts typed nodegraph outputs with an authored literal or no
connection, validating builtin literal syntax. The MaterialX 1.39.5 document
validator accepts both forms and rejects the tested cross-graph connection to
a literal output; LightUSD retains that connection rejection. The native
regression has 225 checks and passes its focused headless CTest. This does not
implement evaluation of unconnected outputs or general graph flattening.

### Connected graph output validation

LightUSD now validates an authored graph output value even when the output is
connected, and rejects output `interfacename`, both when resolving the graph
and when validating a reference to its output. The MaterialX 1.39.5 validator
rejects invalid connected output values and output interface names, and accepts
a valid connected output with a value. Five native regressions bring the focused
test to 230 passing checks. General graph flattening and native parity remain
open.

### Native node-input binding validation

LightUSD graph resolution now rejects node inputs combining a value with a
node, nodegraph or interface connection, and explicitly authored inputs with
no binding. The MaterialX 1.39.5 validator rejects those cases; an omitted
input can still use its nodedef default. Three conflicting-binding regressions
failed before the fix, and all 234 native checks pass afterward, including
the focused headless CTest. General graph flattening and native parity remain
open.

### Document-level output connections

LightUSD now resolves `output`-only node input bindings against document-level
outputs, verifies the referenced source node and its type, and checks authored
output values. MaterialX 1.39.5 accepts the tested valid document output and
rejects a missing reference. Three missing/type/source cases failed before the
fix; the native regression now passes 239 checks and its focused headless
CTest. This does not establish general graph evaluation or flattening parity.

### Indirect document-output dependencies

LightUSD graph ordering now follows document-level output references through
reachable root nodes to upstream nodegraphs, using an iterative traversal
that distinguishes active and completed nodes. It orders indirect and multi-hop
dependencies and rejects cycles through a graph or among reachable root nodes.
MaterialX 1.39.5 rejects the tested cycle returning to a graph. The two
original ordering/cycle regressions failed before the fix; all 244 native
checks and the focused headless CTest pass afterward. This does not claim
complete validation of every root-level node or general flattening parity.

### Compound graph input dependencies

LightUSD graph ordering now includes `nodegraph` connections authored on
compound graph inputs. Two ordering/cycle regressions failed before the fix;
all 247 native checks and the focused headless CTest pass afterward. MaterialX
1.39.5 accepts the tested compound input connection. The ordering is conservative
for unused authored inputs, and full graph-input source-port validation and
indirect root-node traversal remain open.

### Compound graph input source validation

LightUSD now applies its nodegraph-output source validation to compound graph
inputs as well as node inputs. It checks referenced output existence, source
node and types, and output value; it also validates an authored graph-input
fallback value. MaterialX 1.39.5 accepts the tested valid connection and
valid fallback, and rejects missing outputs, mismatched types and invalid
fallbacks. Missing-output and source-value regressions failed before the fix;
all 252 native checks and the focused headless CTest pass afterward. Other
graph-input connection forms and general flattening parity remain open.

### Compound inputs connected to document nodes

LightUSD now resolves and type-checks compound graph inputs connected by
`nodename` to document-level nodes, and follows those nodes' dependencies
when ordering graphs and detecting cycles. MaterialX 1.39.5 accepts the
tested valid root-node source and rejects missing or mismatched sources. Four
regressions failed before the fix; all 256 native checks and the focused
headless CTest pass afterward. General graph-input forms, evaluation and
flattening parity remain open.

### Compound inputs connected to document outputs

LightUSD now resolves `output`-only compound graph inputs against document
outputs using the same source and type validation as node inputs, and follows
the output's root-node dependencies for graph ordering and cycle detection.
MaterialX 1.39.5 accepts the tested valid binding and rejects missing or
mismatched outputs. Four regressions failed before the fix; all 260 native
checks and the focused headless CTest pass afterward. General graph evaluation
and flattening parity remain open.

### Lean geometry-property input evaluation

The Lean document evaluator now has an explicit per-point geometry environment:
`inputSrcWithGeom`, `buildGraphWithGeom` and `evalInGraphWithGeom` resolve
nodedef `defaultgeomprop` bindings, preserve authored connection/value precedence,
and leave missing or ill-typed geometry values unresolved. A Lean theorem
proves every resolved geometry value matches the input type; kernel-checked
regressions cover binding, authored literal override and invalid samples, plus
a complete vector2 graph evaluation. This models the lookup boundary; it does
not implement geometry sampling itself or callback parity with native renderers.
Declaration-driven space and index requests are covered in the following increment.

### Lean geometry-property declaration metadata

Extended the Lean lookup with a parsed `GeomPropDef` record that preserves the
declared alias, optional underlying standard property, type, space and index.
`defaultgeomprop` now resolves by the declaration's `name` and passes the complete
metadata in a typed `GeomRequest` to the per-point sampler. A kernel-checked graph
regression routes the custom alias `uv1` (texcoord, object space, index 1) through
an `add` node; missing declarations remain unresolved. `lake build Test.GraphCoverage`,
`mtlxspec-test` (including authored-binding precedence and declaration-type rejection),
the axiom audit (1,588 theorems), citation checker (63 quote fragments) and generator
`--check` all pass. This models request construction. Pure coordinate math follows below;
automatic transform sampling and native callback parity remain open.

### Lean geometry coordinate-space transforms

Added fixed-size rational affine math for model, object, world and view spaces.
Points include translation, directions omit it, and normals use the transpose of the
corresponding inverse linear transform. Kernel-checked examples cover a translated,
nonuniform object/world pair, object-to-world and world-to-object points, a direction,
the normal covector step, and a model/world identity transform. A full nodegraph proof
converts a sampled world position through a `Pobject` default before evaluating an add
node. The Lean CTest gate passes 5/5, citation and issue-tag gates pass 2/2, generator
`--check` is clean, and report pages build successfully. Normalization after the
covector transform, matrix-pair consistency/invertibility, binary32 parity, and native
model-space support remain open; this is exact rational math, not a GPU/native parity claim.

### MaterialXView image comparison rerun (2026-11-14)

Built MaterialX 1.39.6's `MaterialXView` out of source and enabled the optional
`materialxview_image_comparison` CTest. The current comparison script exercised
63 scenes against the LightUSD CPU path tracer; all passed, with linear RMSE
from 0.000152 to 0.013254 and each channel mean within the gate's 0.01 limit.
The 15 official examples cover OpenPBR default, carpaint, glass and velvet; Standard
Surface default, gold, glass, plastic, carpaint, velvet, copper and thin film; and USD
Preview default, gold and plastic. Their RMSEs range from 0.001562 to 0.013254.
The default OpenPBR, Standard Surface and USD Preview RMSEs are 0.003031,
0.003179 and 0.001655 respectively. OpenPBR glass passes with two path bounces
(RMSE 0.009517); Standard Surface glass passes at RMSE 0.009449 after removing
double-counted Fresnel reflection from the sampled transmission branch. The new
BSDF regression failed before the fix (1,993 duplicate-reflection samples) and
passes afterward. OpenPBR pearl remains outside the gate at RMSE 0.032038;
Standard Surface jade RMSE is 0.009777 but green channel mean -0.014348, beyond
the bias limit. USD Preview's metalness workflow
now ignores the nodedef's default-black `specularColor`, matching the MaterialX
nodegraph and retaining dielectric Fresnel; explicit specular-workflow color is
preserved. LightRT commit `6b7db50` contains the evaluator fix and 75/75 node-truth
checks; `3d586f6` refreshes the affected USD Preview golden. The full LightRT
`make test`, 26/26 golden check, and 1,467 Lean-vector replay pass. The focused
LightUSD MaterialX selection passed 22/22 tests with three environment-dependent
skips. The complete conformance suite passed 37/37 tests in 175.22 seconds with no skips. Optional
`--include-known-differences` reproduces the two remaining measured differences without
weakening the pass gate. See the [dated validation report](validation/materialxview-2026-11-14.md).
OSL image comparison remains open: `oslc` is installed, but the MaterialX OSL `testrender`
executable is unavailable on this host.

Reproduce after building MaterialXView and configuring `MATERIALX_VIEW`:

```sh
ctest --test-dir build -R '^materialxview_image_comparison$' --output-on-failure
```


### Unified-noise jitter boundary coverage — 2026-11-14

Added 18 Lean-generated probes at jitter 0 and 2 across 2D and 3D Perlin, Cell,
Fractal, Worley Distance and Worley Solid branches. The expanded 263-vector table exposed
a Tydra constant-folder discrepancy for 3D Fractal at jitter 0: converting degrees with a
pre-rounded radians constant differed from LightRT's multiply-by-π-then-divide operation
order. Tydra now follows that binary32 operation order. The volume transform regression now
authors `position.space=world` explicitly, since its default is object space. Verification: the
LightUSD core vector test passed 296 checks, the Tydra executable replayed all 263 approximate
vectors and passed, LightRT replayed 1,485 vector records with zero failures, and all 12
canonical vector-copy checks passed. The complete conformance CTest suite then passed 37/37 in
176.93 seconds, including the 63-scene MaterialXView comparison, Lean build/tests/axioms and
corpus diff. `node pages/build.mjs` completed cleanly after updating the report.


### Lean checked geometry transforms — 2026-11-14

Normals now pass through exact-rational normalization after inverse-transpose conversion.
Zero remains zero; vectors whose magnitude is irrational return `none` because the evaluator
represents only rational results. Renderer transform contexts also have a decidable affine-pair
check: both forward/inverse compositions are checked on the origin and three basis points, which
determines an affine map. `transformSpace3QChecked` rejects inconsistent model/world, object/world
or view/world pairs before conversion. Kernel-checked tests cover the valid context, a malformed
pair, normalized and zero normals, and the partial irrational case. This closes the Lean
normalization and pair-consistency modeling gap; it does not establish binary32 parity, native
callback parity, or LightRT model-space support.

LightRT `21d7c2d` and the LightUSD vendor sync `17b8a30ce` now provide model/world point and
direction transforms plus inverse-transpose normal transforms with normalization, including
same-space normals. The LightRT node-truth suite passes 80/80 and its full native test target
passes. LightUSD's vendored `lusdrender` rebuilds; CPU MaterialX graph and validation CTests pass.
The OpenPBR parity CTest did not return an observable result in this sandbox and remains
unverified. Renderer-supplied transform matrices are consumed; per-point `defaultgeomprop`
callback integration, GPU parity and native binary32 parity remain open.

LightRT `f2bf750` extends the parsed `geompropdef` path to accept `space="model"`; an override
of the standard `Pobject` definition now creates a model-space position node that transforms the
world hit point with the supplied inverse matrix. Its expanded node-truth suite passes 81/81.
LightUSD `88b119e15` syncs this parser change; the rebuilt renderer passes the evaluator, graph,
CPU graph and MaterialX validation CTests. Arbitrary custom-primvar callback sampling and GPU
parity remain open.

LightRT `4a7c3c0` extends generated `texcoord` geometry nodes to nonnegative indices and adds an
optional indexed UV callback to the shading context. A document-level regression overrides `UV0`
with `index=1` and samples the callback value `(0.375, 0.625)`; UV0 remains the fallback when the
callback declines the requested set. LightRT node-truth passes 83/83 and its full native suite
passes. LightUSD `120e25380` syncs the evaluator and parser, rebuilds `lusdrender`, and passes four
focused evaluator/graph/validation CTests. Arbitrary custom-primvar callback sampling and GPU
parity remain open.

LightUSD `bfa25108d` adds a vendor-side CTest that parses the UV0 alias/index-1 override and
checks that the `ShadeContext` callback returns `(0.375, 0.625)` through the generated geometry
node. The focused evaluator CTest passes. This verifies callback delivery, while renderer scene
UV1 population and arbitrary custom-primvar callbacks remain open.

EON energy (2026-11-14): `EnergyEON.lean` and `EnergyEONIntegral.lean` prove `eon_albedo_le_rho`: for
`0 <= rho <= 1`, `sigma >= 0` and every view angle below grazing, the iterated hemispherical integral of the
full EON BRDF (the PBRSpec single-scatter term `eonSingleScatter` plus the multiple-scatter term
`eonMultiScatter`) is at most `rho`, hence at most one. The proof computes the azimuthal integral exactly
(`integral_eon_sOverT`), the polar integral by splitting at the view angle (`eon_polar_integral`),
shows the single-scatter albedo equals `rho * eonDirectionalAlbedo` (`eonSingleScatterAlbedo_eq`), the
cosine average of that albedo equals `eonAverageAlbedo` (`eon_cosine_average`, via an explicit
antiderivative of Fujii's `G`), and bounds `G <= pi/2 - 2/3` (`eonG_le`, no calculus: `sin x <= x` plus a
polynomial inequality) so that `E <= 1`. Grazing view (`theta_o = pi/2`) is not covered by the integral
identities (the closed form there is a limit).

3D binary32 rotation (2026-11-14): `Binary32Rodrigues.lean` instantiates the rounding model for
`unifiedRotate3dBinary32`. `fl_mul_err`/`fl_add_err`/`fl_sub_err` propagate error through each
rounded operation; `dot_err`, `cross_err`, `factor_err` and `coord_err` follow the pipeline order
(`(ax x + ay y) + az z`, `ay z - az y`, `dot (1 - c)`, `(x c + cross s) + ax factor`);
`unifiedAxis_binary32_error` bounds the axis normalised in binary32 from `(0.1, 1, 0)` by `5u`
per component; `unified3d_binary32_error` combines these with `unifiedAngle_binary32_error` and
`rod3_error`: every coordinate is within `M (2 (angleErrBound J + εf) + 150 u)` of the exact
`rod3 (unifiedAngle j) unifiedAxis` for every jitter `|j| ≤ J` and point, `M = |x| + |y| + |z|`
(`cosf`/`sinf` accuracy `εf ≤ 1` is a parameter; overflow and subnormals remain outside the model).

### Legacy upgrade parity, sheen energy finding and rough transmission — 2026-11-14

LightUSD `679c162e9` ports the reference legacy upgrade ladder (1.23 to 1.38); eight authored fixtures and
the five syntax fixtures are identical to the reference and `tests/upgrade-diff-allowlist.txt` is empty.
LEAN-701 records that the specification's sheen formula has directional albedo above 1 (up to 1.495),
so no energy bound can be proved; `scripts/check-lobe-energy.py` checks this and the EON closed form
numerically. The OSL rough-transmission probe gap (RMSE 0.152) is a modelling difference: LightRT
implements single-scatter GGX (matching an independent quadrature) while OSL is energy-compensated.
Open: GPU hardware parity (and the float-model limits above).
