# Findings registry

Every row is tagged `SPEC-ISSUE: LEAN-NNN` at the Lean declaration that models it
(`scripts/check-lean-issues.sh` enforces the bijection) and cites the vendored
specification by document and line (`scripts/check-lean-spec-citations.py` checks
that the quoted text is at the cited lines).

`spec` names a document under `materialx/1.39/spec/` (`Specification` =
`MaterialX.Specification.md`, `StandardNodes`, `PBRSpec`, `GeomExts`, `Supplement`).

Status values:

- `confirmed` — the divergence between the specification text and the reference
  MaterialX library (wheel 1.39.5) was reproduced by running the reference.
- `derived` — follows from the reference's shipped sources or data by a proof or by evaluation
  in the model (for example a reference nodegraph evaluated with the model's graph semantics);
  the reference library itself was not run.
- `candidate` — read off the reference source; neither reproduced nor derived.
- `note` — an underspecification with no observable divergence.

All ten `confirmed` rows are replayed by `tests/reference_issue_replay.py`
against exactly MaterialX 1.39.5 (`reference_issue_replay` CTest gate when the
reference Python paths are configured). The replay checks observations rather
than inferring them from the Lean witnesses.

Kinds: `spec-gap` (the text does not determine the behaviour), `ref-differs` (the
reference contradicts the text), `impl-bug` (LightUSD or LightRT contradicted both
and was fixed).

ID ranges: 0xx document format and values, 1xx nodedefs and graphs, 2xx
math/channel/conditional nodes, 3xx compositing/adjustment/color, 4xx procedural and
noise, 5xx texture, 6xx pbrlib BSDFs, 7xx OpenPBR, 8xx geometric and units.

| id | decl | spec | claim / defect | kind | status |
| --- | --- | --- | --- | --- | --- |
| LEAN-001 | `parseInt`, `parseDec` | Specification L159-164 | Numeric literal syntax is given only by two examples ("1", "1.0"); sign, exponent, leading/trailing dot and trailing characters are undefined. The reference uses stream extraction: `1.0abc` reads as 1.0, `0x10` as 0, and the integer `1.7` as 1. The model accepts `[+-]? digits? ('.' digits?)? ([eE][+-]? digits)?` over the whole token. | spec-gap | confirmed |
| LEAN-002 | `fields`, `refTokens` | Specification L177 | "separated by commas (with or without whitespace)": the reference also splits on spaces and drops empty tokens, so `1 2 3`, `1,,2,3` and `1,2,3,` are all accepted as a color3. | ref-differs | confirmed |
| LEAN-003 | `validNameChars`, `refValidNameChars` | Specification L130 | "MaterialX names are case-sensitive and are not allowed to begin with a digit": the reference `isValidName` accepts `1abc`, the empty string and names containing `:`. | ref-differs | confirmed |
| LEAN-004 | `defaultValue` | Specification L623 | "an appropriate-length array consisting of the default value for the array's base type": the length is not defined; the model uses the empty array. | spec-gap | note |
| LEAN-005 | `splitStrArrayAux`, `refParseStrArray` | Specification L324 | "a comma or semicolon preceded by a backslash is interpreted as a regular comma or semicolon rather than as a separator": the reference does not implement the escapes; `a\,b, c` yields three members `a\`, `b`, `c`. | ref-differs | confirmed |
| LEAN-006 | `addUnique` | Specification L128 | "no two elements within the same scope (i.e. elements with the same parent) may share a name": the reference reader silently keeps the first of two same-named siblings instead of rejecting the document. | ref-differs | confirmed |
| LEAN-007 | `expand`, `expandInPlace` | Specification L326 | "the children of which are added to the root element of the including document": neither position nor precedence is specified. The reference imports every include before the document's own children, so an included element shadows a same-named local one that precedes the `xi:include`. | spec-gap | confirmed |
| LEAN-008 | `tokenSubsts` | Specification L578 | "The value of a specified token declared in the containing nodegraph's <nodedef> interface": the reference also substitutes tokens declared on the node itself, on a compound nodegraph and on any enclosing element (TestSuite `token_graph.mtlx` relies on it). | ref-differs | confirmed |
| LEAN-101 | `resolveStrict`, `resolveRef` | Specification L605 | "the types of a node's inputs and outputs are sufficient to disambiguate which signature of the applicable version of a node is intended": an instance that omits inputs agrees with several signatures (e.g. `multiply` color3 × color3 and color3 × float). No rule is given; the reference takes the first definition in document order. Nine nodes of `stdlib_ng.mtlx` are resolved this way. | spec-gap | confirmed |
| LEAN-103 | `versionCompatible`, `refVersionCompatible` | Specification L960 | "the minor version is assumed to be \"0\" if not provided": the reference compares version strings byte for byte, so a node requesting version `2` does not find the nodedef declared `2.0`. | ref-differs | confirmed |
| LEAN-104 | `outTypeOf` | Specification L970 | "NodeDefs must define one or more child <output> elements": the reference accepts a nodedef without outputs and reports its type as `color3` (TestSuite `_options.mtlx`). | ref-differs | confirmed |
| LEAN-201 | `roundQ` | StandardNodes L1063 | "Round each channel of the incoming float/color/vector values to the nearest integer value.": halfway cases are not specified. The GLSL target emits `round()`, whose halfway behaviour is implementation-defined; the model rounds halves away from zero. | spec-gap | note |
| LEAN-202 | `moduloQ` | StandardNodes L981 | "Modulo always returns a non-negative result.": every reference target computes `in1 - in2*floor(in1/in2)`, which is non-positive for a negative divisor (`modulo(1, -3) = -2`, proven as `moduloQ_negative_witness`). The claim holds only for `in2 > 0` (`moduloQ_nonneg`). | ref-differs | derived |
| LEAN-203 | `switchIndex` | StandardNodes L2114 | "the output comes from input floor(`which`)+1, clamped to the 1-10 range": the nodegraph definitions `NG_switch_*` in `stdlib_ng.mtlx` return zero, not `in10`, when `which` is 10 or more. Found by evaluating the 16 reference nodegraphs with the model's graph semantics. | ref-differs | derived |
| LEAN-204 | `powerQ` | StandardNodes L1078 | The behavior of a negative base raised to a non-integral exponent is not specified; real-valued power is undefined there. | spec-gap | note |
| LEAN-205 | `rotate2d` | StandardNodes L1473 | The text says positive angles rotate counter-clockwise, while reference GLSL and OSL rotate clockwise. The model follows the text and LightUSD behavior. | ref-differs | derived |
| LEAN-206 | `lineR_radiusBoundary_isInside` | StandardNodes L592 | "2D line pattern: outputs 1 if texcoord is at less than `radius` distance from a line segment": the shipped `NG_line_float` graph returns 1 at exact equality because `ifgreater` returns zero only when distance is strictly greater than radius. | ref-differs | derived |
| LEAN-207 | `checkerboardFactorQ`, `checkerboardR` | StandardNodes L577-585 | "2D checkerboard pattern": the text calls `uvoffset` an offset but does not give its sign or the cell phase for `color1`; `NG_checkerboard_color3` subtracts it before flooring and mixes `color2` to `color1` using the modulo-2 sum of cell indices. | spec-gap | derived |
| LEAN-208 | `hexagonFactorQ` | StandardNodes L598-603; `NG_hexagon_float` | Interior points produce a negative `p3.x+p3.y` input to `sqrt`; the graph then relies on an IEEE NaN comparison in `ifgreater` to select the inside value. The prose does not define negative-square-root or NaN comparison behavior. The model captures the intended inside/outside result directly. | spec-gap | derived |
| LEAN-301 | `burnQ`, `dodgeQ` | StandardNodes L1800-1818 | `burn` is given as `1-(1-B)/F` and `dodge` as `B/(1-F)` with no rule for F = 0 and F = 1. The reference GLSL returns 0 there, and does so before applying `mix`, so the result ignores `mix`; the model returns 0 for the operator and then mixes with `bg`. Replayed through genosl/`testshade`: `fg = 0` (burn) and `fg = 1` (dodge) with `bg = mix = 0.5` give 0, where mixing would give 0.25. | spec-gap | confirmed |
| LEAN-302 | `unpremult` | StandardNodes L1748 | "If the Alpha value is zero, the `in` value is passed through unchanged.": the reference GLSL `mx_unpremult_color4` divides by alpha unconditionally. Replayed through genosl/`testshade`: `in = (0.2, 0.4, 0.6, 0)` gives RGB `(0, 0, 0)`, because OSL defines division by zero as 0. | ref-differs | confirmed |
| LEAN-303 | `luminance` | StandardNodes L1652 | "Applications which support color management systems may choose to retrieve the luma coefficients of the working colorspace from the CMS": an unauthored `lumacoeffs` therefore has no single specified value, although the nodedef declares the ACEScg triple as its default. LightRT uses the Rec.709 coefficients of its working space. | spec-gap | note |
| LEAN-401 | `perlin2`, `cell2` (module `Noise`) | StandardNodes L364-432 | "2D Perlin noise in 1, 2, 3 or 4 channels." and "2D cellular noise, 1 or 3 channels (type float or vector3).": the noise functions are named, not defined. The hash (Jenkins lookup3 with a particular seeding), the gradient sets and the normalization constants 0.6616 and 0.9820 exist only in the reference source `mx_noise.glsl`. The model transcribes that source. | spec-gap | note |
| LEAN-402 | `cell2Vec3` | StandardNodes L432 | "2D cellular noise, 1 or 3 channels (type float or vector3).": `stdlib_defs.mtlx` declares only `ND_cellnoise2d_float` and `ND_cellnoise3d_float`; a vector3 instance resolves to no definition. | ref-differs | derived |
| LEAN-501 | `TextureFilter` | StandardNodes L205-207 | The allowed `cubic` filter token is named, but the reconstruction kernel is not specified, so cubic-filtered samples are not uniquely determined by the text. LightRT now selects Catmull-Rom convolution as an explicit renderer choice; this does not resolve the specification gap. | spec-gap | note |
| LEAN-701 | `sheenBRDF` | PBRSpec L787-791 | The Conty-Kulla sheen BRDF `c D(θh) / (4 (cos θi + cos θo − cos θi cos θo))` carries no normalization, so the lobe is not energy conserving: with unit tint `c` and low roughness its directional albedo exceeds 1 (1.495 at roughness 0.05 and `θo ≈ 1.55`, 1.151 at roughness 0.1; `scripts/check-lobe-energy.py`, converged under grid refinement). The statement that a sheen lobe reflects at most the incident energy is therefore false for the specified formula; implementations bound it with a fitted albedo (LightRT's Zeltner sheen response). | spec-gap | derived |
| LEAN-702 | `openPbrGlass` | PBRSpec L286, L1142 | The microfacet BTDF used by `dielectric_bsdf` in T mode already carries `1 − F` per microfacet, and `layer` additionally scales its base by the R top's transmittance `1 − E_R`. The OpenPBR graph layers `dielectric_bsdf(R)` over `dielectric_bsdf(T)`, so glass transmits `(1 − E_R)(1 − F)` instead of `1 − F`: about 5% lost per smooth interface at IOR 1.6 (`smoothInterface_double_fresnel_ior16`). Read off `open_pbr_surface.mtlx` and the reference GLSL/OSL closures; OSL comparison probes confirm the extra factor (`issues/materialx/02`). | spec-gap | derived |
| LEAN-703 | `f82Literal` | PBRSpec L697-712 | With black facing reflectance and zero edge tint the Hoffman dip gives −25/768 at cosine 1/2. The conservative reading clamps the result (`f82_negative_witness`). | spec-gap | derived |
| LEAN-704 | `amplitude` | PBRSpec L2352-2375 | The Zeltner Gaussian plus offset is negative at normal view and roughness 1/10 (`amplitude_negative`). The passive lobe removes negative power before normalization. | spec-gap | derived |
| LEAN-705 | `qualitative` | PBRSpec L478-497 | White thin-wall qualitative Oren–Nayar exceeds one for roughness 1/10 and view π/2 − 1/10 (`qualitative_overshoot`). Divide by the larger of unity and the exact white integral. | spec-gap | derived |
| LEAN-706 | `fittedSmooth` | PBRSpec L365-372 | A smooth white mirror has exact albedo one. At view cosine 1/10 the fitted compensation gives albedo strictly between 1.089 and 1.09 (`fitted_gain_overshoot`). The conservative reading omits the fitted multiplier. | ref-differs | derived |

## Implementation defects found

Defects in LightUSD and LightRT that contradicted both the specification and the reference, found
by the vectors or the differential and fixed. These carry no `SPEC-ISSUE` tag.

| id | where | defect | found by | fixed in |
| --- | --- | --- | --- | --- |
| IMPL-001 | LightRT `mtlx_eval.c` | `dot` was evaluated as `dotproduct` (its pass-through case was unreachable) | `MTLX_EVAL` vectors; LightRT's own `node_truth` already failed on it | LightRT `ddefd1b` |
| IMPL-002 | LightRT `mtlx_eval.c` | `plus` and `minus` were treated as `add`/`subtract` on `in1`/`in2`, ignoring `fg`, `bg` and `mix` | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-003 | LightRT `mtlx_eval.c` | `multiply` of two matrices multiplied component-wise | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-004 | LightRT `mtlx_eval.c` | `dotproduct` of vector4 ignored the fourth channel | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-005 | LightRT `mtlx_eval.c` | `luminance` and `saturate` ignored an authored `lumacoeffs` and dropped the alpha channel of color4 | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-006 | LightRT `mtlx_eval.c` | `unpremult` returned black for zero alpha instead of passing the input through | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-007 | LightRT `mtlx_eval.c` | `switch` rounded `which` to nearest instead of taking the floor | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-008 | LightRT `mtlx_eval.c` | `convert` left a missing fourth channel at 0 and did not replicate a scalar into it | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-009 | LightRT `mtlx_eval.c` | `combine2` only built a vector2; the color3+float and vector variants were wrong | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-010 | LightRT `mtlx_eval.c` | `remap` and `contrast` used only the first channel of color/vector-typed parameters | `MTLX_EVAL` vectors | LightRT `ddefd1b` |
| IMPL-011 | LightRT `mtlx_doc.c` | inputs an instance omits took hard-coded defaults that differed from the nodedef (e.g. `ifgreater.value1`, `invert.amount`, matrix identity, `premult` alpha) | `MTLX_EVAL` vectors | LightRT `ddefd1b` (nodedef table) |
| IMPL-012 | LightRT `mtlx_doc.c` | a nodegraph `fileprefix` was appended to the document one instead of replacing it; node- and input-level `fileprefix` were ignored | reading the loader against `resolvedFilename`; no automated test covers LightRT's loader | LightRT `ddefd1b` |
| IMPL-013 | LightRT `mtlx_eval.c` | `fractal3d` with a color3/vector3 output replicated the float noise into every channel and used only the first amplitude channel | noise `MTLX_EVAL` vectors | LightRT `581c9a6` |
| IMPL-014 | LightRT `mtlx_eval.c` | `rgbtohsv` and `hsvtorgb` dropped color4 alpha | `MTLX_EVAL` vectors | LightRT `a48dbf6` |
| IMPL-015 | LightRT `mtlx_eval.c` | `safepower` used clamped power instead of sign-preserving power | `MTLX_EVAL` vectors | LightRT `a48dbf6` |
| IMPL-016 | LightRT `mtlx_eval.c` | `atan2` read `in1`/`in2` instead of MaterialX `iny`/`inx` | `MTLX_EVAL` vectors | LightRT `a48dbf6` |
| IMPL-017 | LightRT `mtlx_eval.c` | normalize, magnitude and distance ignored vector4's fourth channel | `MTLX_EVAL` vectors | LightRT `a48dbf6` |
| IMPL-018 | LightRT `mtlx_eval.c` | `hsvadjust` clamped saturation and value contrary to node semantics | `MTLX_EVAL` vectors | LightRT `a48dbf6` |
| IMPL-019 | LightRT `mtlx_eval.c` | `ramptb`, `ramp4` and `splittb` inverted the documented V axis | `MTLX_EVAL_APPROX` vectors | LightRT `a640b3b` |
| IMPL-020 | LightRT `mtlx_eval.c` | Worley feature-point channels used hash bytes instead of the reference GLSL cell-noise channels | `MTLX_EVAL_APPROX` vectors | LightRT `8dd2a78` |
| IMPL-021 | LightRT `mtlx_eval.c` | BSDF, EDF and VDF mix defaulted to 0.5 for graphs without injected nodedef inputs instead of the specified 0.0 | in-memory closure mix regressions | LightRT `398db9a` |
| IMPL-022 | LightRT `mtlx_eval.c` | Layered opaque diffuse top closures did not attenuate the base by uncovered coverage | diffuse layer graph coefficients and render validation | LightRT `1daffcb` |
| IMPL-023 | LightRT `pathtrace.c`, `pathtrace_wf.c` | Standalone integrators left the MaterialX view direction zero at each surface hit | view-dependent emission renders on both CPU integrators | LightRT `1f01253` |
| IMPL-024 | LightRT `mtlx_eval.c` | Sheen tops failed to attenuate underlying closures by view-dependent directional albedo | sheen layer point and rendered image regressions | LightRT `e700f11` |
| IMPL-025 | LightRT `mtlx_eval.c`, `bsdf.c` | Explicit conductors collapsed into global metalness, discarding diffuse mixtures and underlayers | conductor graph, furnace and rendered mixture regressions | LightRT `8967e2a` |
| IMPL-026 | LightRT `mtlx_eval.c`, `bsdf.c` | Conductor closures discarded their second roughness component and tangent orientation | 60-digit response vectors, graph and directional-light render regressions | LightRT `7dc1d03` |
| IMPL-027 | LightRT `bsdf.c` | Sampling probabilities used an extra denominator epsilon, leaving a residual selection probability unrepresented in the PDF | lobe-probability sum and Monte Carlo furnace checks | LightRT `99e5a9e` |
| IMPL-028 | LightRT `bsdf.c` | Smooth GGX density lost precision near the normal and the reflection Jacobian used an added epsilon | smooth normal-incidence proposal PDF regression | LightRT `99e5a9e` |
| IMPL-029 | LightRT `bsdf.c` | Nonfinite aggregate specular roughness could produce nonfinite GGX proposals | mixed conductor nonfinite-roughness sampling regression | LightRT `ac60f55` |
