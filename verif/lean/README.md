# Lean formalization of MaterialX 1.39

Lean `v4.35.0` with Mathlib `v4.35.0`.

```sh
lake exe cache get      # prebuilt Mathlib
lake build              # model and proofs
lake exe mtlxspec-test  # runtime checks of the computable definitions
lake exe mtlxspec-gen --out ../../tests/generated/lean          # write vectors
lake exe mtlxspec-gen --check --out ../../tests/generated/lean  # drift check
lake env lean Audit/Axioms.lean                                 # axiom audit
lake exe mtlxspec-check-corpus [--lib FILE]... [--stats] FILE   # resolved dump / statistics

lake exe mtlxspec-cap-sliver-tree D                          # ideal-only cap-sliver partition
lake exe mtlxspec-cap-sliver-scalar-tree D                    # scalar first-jet cap-sliver partition
lake exe mtlxspec-cap-sliver-cache INPUT OUTPUT              # reusable radius/phase/point certificates
```

## Finite arithmetic continuation

[`doc/validation/verified-binary32.md`](../../doc/validation/verified-binary32.md)
describes the executable finite binary32 core, native replay boundary and the
all-finite sine/cosine absolute-error theorem. `VerifiedSinCosCorrect.sincos_finite_error`
proves both errors <= `2^-20`; the root build and axiom audit include its dependencies.
`VerifiedReductionBits` proves the native bit-level reduction. `NoiseRotationConcrete`
uses the verified sin/cos in the 2D/3D unified-noise rotation bounds.

`Binary32Special.lean` (2026-11-16) adds the special-value behaviour that the error
theorems exclude: NaN propagation for add, sub, mul and div; invalid operations (inf x 0,
0/0, inf/inf, inf - inf); division by zero (xor-signed infinity, only `divideByZero` set);
and signed zeros under round-to-nearest (`roundRat_zero`, (+0)+(-0) = +0, 1 - 1 = +0).
LightRT `vf_special` and LightUSD `tool-lusdrender-mtlx-vf-special` replay 22 of these
cases against the native `mtlx_vf_*` ops bit for bit, flags included. The native ops
canonicalise NaN results as the model does.

`AlbedoTableCert.lean` (2026-11-16) states conditional real-arithmetic soundness lemmas for `--energy-mode conservative`,
with the certified albedo table as an explicit oracle hypothesis
([certified albedo](../../doc/validation/certified-albedo.md)).

## Modules

| Module | Specification | Contents |
| --- | --- | --- |
| `MtlxSpec/Name.lean` | Specification L126-130, L420-424 | Name grammar, qualified names; strict vs reference validity |
| `MtlxSpec/Value.lean` | Specification L134-235, L324, L623 | Types, value-string grammar for every base and array type, defaults |
| `MtlxSpec/Xml.lean` | Specification L303-326 | Element tree, entity coding, executable reader and canonical printer |
| `MtlxSpec/Doc.lean` | Specification L326-381, L537-581 | Scoped attributes (colorspace, fileprefix), interface tokens, versions, XInclude expansion |
| `MtlxSpec/NodeDef.lean` | Specification L589-625, L950-1020 | Node definitions, inheritance, versions, namespaces, signature resolution |
| `MtlxSpec/Graph.lean` | Specification L110, L611-658, L1157-1224 | Node graph evaluation semantics, fuel and totality results, semantic congruence, and both value-bound and source-preserving graph-call flattening transforms |
| `MtlxSpec/Dump.lean` | — | The canonical resolved-document dump compared across implementations |
| `MtlxSpec/Ops.lean`, `MtlxSpec/OpsReal.lean` | StandardNodes L868-2318 and reference graphs in `stdlib_ng.mtlx` | Rational-closed and real-valued standard operators, including powers, roots, logs, trigonometry, vector operations, HSV, ramps, splits, circle, line, checkerboard, grid, crosshatch and hexagon |
| `MtlxSpec/Noise.lean` | StandardNodes L364-451 | Jenkins lookup3 hash over `UInt32`; Perlin, fractal, cell noise and 2D/3D Worley Distance and Solid styles over exact rationals; unified-noise composition for Perlin, Cell, Worley Distance/Solid and Fractal, with real-valued distance output and selected exact rational rotations |
| `MtlxSpec/Bsdf.lean` | PBRSpec L150-153, L319-347, L478-502, L521-532, L572-590, L628-647, L697-710, L781-790, L840-861, L430-431, L952-1040, L1095-1165, L2186-2238 | GGX distribution, height-correlated Smith masking-shadowing and their proved invariants, dielectric and generalized Schlick Fresnel, qualitative and EON Oren–Nayar, Burley diffuse with physical-domain response bounds and reciprocity, conductor Fresnel, Conty–Kulla sheen with distribution and response nonnegativity plus response reciprocity, uniform/generalized EDF emission, Beer–Lambert absorption, extinction, single-scattering albedo, volume source and Henyey–Greenstein VDF, and pointwise BSDF mix/layer algebra; LightRT isotropic GGX point-response model with its Smith term proved equal to PBRSpec G2 for unit upper-hemisphere directions |
| `MtlxSpec/OpenPBR.lean` | PBRSpec L1972-2150; `libraries/bxdf/open_pbr_surface.mtlx` | OpenPBR 1.1.2 nested mix-expression evaluator, thin-walled subsurface and base-lobe coefficients; graph-derived coat F0, Kcoat, per-channel Emetal/Edielectric/Ebase, base darkening and coat attenuation with unit-range proofs; ten exact example-material vectors |
| `MtlxSpec/Texture.lean` | Specification L346, L351-368; StandardNodes L81, L105-124, L195-207 | sRGB ↔ linear Rec.709 channel transfer, with decode range proofs and encode clamp/endpoints; cmlib gamma-decoding curves for Rec.709, AP1 and AdobeRGB, exact rational ACEScg/AdobeRGB matrices to linear Rec.709, and color4 alpha preservation; exact-rational address maps, closest/linear/Catmull–Rom axis kernels, rectangular 2D image sampling with lower-left UV origin and constant-default behavior, tiledimage coordinate transform, round-up/down box-filtered mip pyramids, and trilinear LOD sampling |
| `MtlxSpec/Eval.lean` | Specification L611-625, L1019 | Documents to evaluable graphs: definition resolution and default binding per node |

## Integrated energy additions

`IntegratedEnergy.lean` proves directional-energy mix/layer and finite-stack
closure with explicit integrability and nonnegativity. `IntegratedLobes.lean`
connects the existing GGX bound and Lambert normalization to that interface.
`HemisphereCoordinates.lean` proves the projection Jacobian, and
`IntegratedAngular.lean` puts GGX and EON in a common azimuth-integrated
representation. `OpenPBRIntegrated.lean` proves the contract for the existing
OpenPBR graph and its opaque specialization. The concrete
`opaqueGgxEonSurface_energy_bounds` discharges all individual-lobe budgets; it
uses exact remaining-energy throughput, with sheen and transmission disabled.
The other OpenPBR theorem explicitly requires contracts for unsupported lobes.

The existing real and binary32 rotation modules cover 2D and 3D pipelines;
finite exponent range and actual sinf/cosf accuracy are not proved. EON energy
is proved below exact grazing; it is no longer numerical-only. Existing
pointwise BSDF fraction budgets are separate from hemispherical energy bounds.
See [integrated energy](../../doc/validation/integrated-energy.md) for exact
premises, native diagnostics, limiting cases and numerical findings.

## What is proven

- **Names**: a valid name is non-empty, does not start with a digit and contains no `:`; the
  reference accepts every valid name and strictly more (three witnesses).
- **Values**: every parsed value has the requested type; an aggregate has exactly the type's
  channel count; defaults are well typed; the specification's own examples parse to the stated
  values; three witnesses separate the strict grammar from the reference.
- **Documents**: local attributes override inherited ones; the two file-prefix snippets of the
  specification resolve to the same file names; imported children never duplicate a name; a
  self-including document is rejected; hoisted and in-place include expansion differ (witness).
- **Node definitions**: an own port declaration overrides an inherited one and an undeclared one
  is inherited; whenever strict resolution determines a definition, reference resolution picks
  the same one; ambiguity and version-string witnesses.
- **Graphs**: evaluation is monotone in fuel, so the denotation of a node output is a partial
  function (`Denotes.unique`); a graph with a ranking of its nodes (a DAG) whose interface is
  bound and whose node functions are total has a value at every node output
  (`denotes_total`); a self-loop has no value. Replacing a node semantics with a pointwise-equal
  implementation preserves evaluation and denotation (`evalNode_sem_congruent`,
  `Denotes_sem_congruent`); preserving each name lookup across a graph rewrite also preserves
  evaluation and denotation (`evalNode_graph_congruent`, `Denotes_graph_congruent`). Rebinding
  graph interface inputs pointwise preserves evaluation and denotation too
  (`evalNode_iface_congruent`, `Denotes_iface_congruent`). Renaming every node and internal node
  reference preserves denotation under a matching lookup condition (`evalNode_rename_congruent`,
  `Denotes_rename_congruent`). The `flattenCall` transformation substitutes resolved interface
  values, removes the call declaration, redirects caller references, and appends the copied body
  under a namespace. `Denotes_flattenCall_body` proves the implementation output is preserved in
  the combined graph. `Denotes_flattenCall_caller` proves equivalence under the stronger premise
  that the call output agrees at every identical fuel. `Denotes_flattenCall_caller_forward` needs
  only a denotational call-output contract and preserves successful caller outputs even when the
  inlined body needs more fuel; its lookup condition applies to names already declared by the
  caller. `Denotes_flattenCall_caller_equiv` proves both directions for declared caller nodes
  whose ordinary dependencies resolve in the caller graph, given a bidirectional denotational
  call-output contract. A regression proves this for a body that is one evaluation level deeper.
  `flattenCallSources` preserves mapped inputs as caller literals, interfaces, or node ports.
  `evalNode_sourceBind_denotes_forward` and `_reverse` prove body denotation equivalence when each
  copied interface source denotes the value supplied to that body interface; the finite-input
  helper reconciles caller/body fuel differences. `Denotes_graphCall_flattenCallSources_output_iff`
  then derives a named graph-call output contract for the source-preserving transform, and
  `Denotes_flattenCallSources_caller_equiv` handles declared caller nodes given that contract,
  preserved lookups, and closed caller dependencies. `Test.GraphFlatten` checks a node-connected
  input remains connected and the copied graph output retains its denotation. Successful input
  evaluation now derives the interface-source correspondence from preservation of the caller's
  node-port input denotations; literals and caller interfaces require no extra premise. A further
  theorem proves preservation for a dependency-closed upstream region of arbitrary depth. Its
  caller lookups follow from declared nodes, closure and exclusion of the removed call; body
  lookups follow from an injective namespace disjoint from retained caller names. The simulation
  is fuel-by-fuel and does not assume acyclicity. The call-output theorem still assumes those
  structural conditions, non-call operations and successful input evaluation; deriving these
  conditions from general graph well-formedness remains open. A source-level call-output theorem
  handles node, literal and interface output connections independently for any declared output;
  undeclared outputs are undefined. `flattenCallPorts` rewrites each caller port to its own copied
  source, routing undeclared outputs to a fresh absent node.
  `Denotes_flattenCallPorts_caller_equiv_of_fresh_names` proves equivalence for downstream caller
  nodes of a single call under explicit namespace and sentinel freshness, a closed upstream input
  region, successful call inputs, closed caller dependencies, and non-call operations elsewhere.
  `DenotesGraphOutput_flattenCallPorts_equiv_of_fresh_names` additionally covers caller graph
  outputs, including outputs connected directly to a call port; non-call referenced nodes must be
  declared. Regressions exercise distinct output routes and an undefined missing output. Deriving
  these premises automatically and handling arbitrary nested or multiple calls remain open.

- **Operator nodes**: `mix` endpoints; a blend with `mix = 0` returns the background; `clamp`
  lands in its range and is idempotent; `smoothstep` stays in [0, 1] and hits both endpoints;
  `remap` maps range endpoints to range endpoints; `contrast` fixes its pivot; `modulo` lies in
  `[0, in2)` for a positive divisor and is negative for the witness `modulo(1, -3)`; `over` with
  an opaque or an empty foreground; `unpremult ∘ premult` is the identity for non-zero alpha;
  `screen` is commutative; the `convert` channel-fill rules.

- **Noise**: gradient noise vanishes at every integer lattice point, in 2D and 3D and for every
  channel; fractal noise vanishes there too for an integer lacunarity; cell noise lies in
  [0, 1] and is constant on each unit cell. Worley Distance and Solid styles are modeled over
  exact rationals, though only Distance has cross-implementation vectors so far.
- **Texture addressing and mips**: constant addressing is identity inside [0, 1] and rejects
  coordinates outside it; clamp, periodic and mirror maps return values in their specified
  ranges; clamp is idempotent. Exact box-filtered mip construction covers round-up edge replication
  and round-down odd-edge omission; trilinear sampling clamps explicit LODs to the available chain. Exact cmlib curves model gamma 1.8/2.2/2.4 Rec.709, gamma-2.2 AP1, and gamma-563/256 AdobeRGB; the matrix compositions preserve color4 alpha.
- **EON reciprocity**: single-scatter, multi-scatter and combined EON responses are symmetric under exchange of incident and outgoing direction inputs. The native CPU implementation has pointwise and furnace regressions; this does not prove floating-point parity or full layered OpenPBR equivalence.

- **OpenPBR composition and coat estimates**: the thin-walled reflection/transmission mix partitions unity; the nested diffuse, subsurface and transmission coefficients are nonnegative and sum to at most one under unit-range authored weights; the metal/dielectric mix partitions unity. The graph-derived coat F0/Kcoat expressions are bounded for coat IOR ≥ 1. Per-channel metal/dielectric/base albedo estimates, base darkening, modulated darkening, and coat attenuation preserve [0,1] for unit-range material inputs. CTest checks the 1.1.2 mixture, coat formula, and layer wiring against vendored and current MaterialX graphs; ten material examples have exact drift-checked lobe-weight and coat-formula vectors. Full OpenPBR response parity is not modeled; five Lean-generated pointwise LightRT vectors check the renderer's isolated isotropic GGX implementation model.
- **PBS equations**: GGX is nonnegative for positive roughness axes and even under either tangent
  slope sign reversal; Schlick stays between its endpoint reflectances for unit-range cosine and
  nonnegative exponent when `r0 ≤ r90`; the qualitative Oren–Nayar coefficients satisfy
  `1/2 ≤ A ≤ 1` and `0 ≤ B ≤ 0.45`; the height-correlated Smith
  G2 term is symmetric and nonnegative when its denominator is positive; Schlick takes its `r0`/`r90`
  endpoints (for positive exponent at normal incidence) and the generalized curve reaches its
  `color82` dip; BSDF mix has zero/one endpoints and is invariant under swapping layers and
  complementing the weight; convex mixing preserves nonnegative response, and layering preserves
  nonnegative response and transmittance; vertical BSDF layering is associative and distributes
  over mixes on either side. Mix and layer preserve a per-channel response-plus-transmittance
  budget when each input is assumed to satisfy it; the same holds for any finite stack,
  whose transmittance is the product of its layers. These algebraic results do not prove a
  hemispherical energy bound. Beer–Lambert absorption is
  nonnegative and equals one at zero distance; single-scattering albedo is in [0, 1] for
  nonnegative absorption/scattering with positive extinction; the volume source is nonnegative
  for nonnegative inputs; EON normalization and average albedo equal one at zero roughness; Burley diffuse reduces to Lambertian at normal incidence and its factor stays in `[1/2, 5/2]` with a nonnegative BRDF for unit-range physical inputs; the sheen distribution is nonnegative for positive roughness and a valid half-angle cosine; isotropic Henyey–Greenstein scattering is uniform and the phase
  function is nonnegative on its physical nonsingular domain; nonnegative EDF data with
  nonnegative intensity produces nonnegative emitted radiance.

## What is not proven

- The XML reader is executable tooling (`partial def`); its agreement with the printer is
  tested at run time, not proven.
- `flattenCall` substitutes resolved interface values, removes the call declaration, redirects
  caller references and appends the copied body under a namespace. `Denotes_flattenCall_body`
  proves body-output preservation in the combined graph. `Denotes_flattenCall_caller_forward`
  preserves source caller denotations under a denotational call-output contract, including when
  the flattened body needs additional fuel; the finite-input helper chooses a shared target fuel.
  `Denotes_flattenCall_caller_equiv` proves both directions for declared caller nodes in graphs
  whose ordinary node references resolve locally. The toy regression proves this equivalence and
  demonstrates the depth shift. A separate `flattenCallSources` transformation preserves mapped
  call inputs as original caller sources. Forward and reverse body simulations prove equivalence
  under a source-denotation correspondence; the named-output theorem connects that result to
  graph-call semantics, and the caller-node theorem composes with a bidirectional call-output
  contract. The connected-input regression checks the copied node connection and output. The model does not
  derive every call-output contract from arbitrary source graphs. The corpus checker
  still evaluates nodegraph definitions directly and compares selected definitions with their
  node formulas.
- Approximate real-valued standard nodes are checked against LightRT with tolerance 1e-4. Coverage
  includes powers, roots, logs, trig, vector math, HSV, range, reflect/refract, place2d and
  trianglewave, linear/bilinear ramps, split mattes, circle, line and hexagon. Unified non-default-jitter Fractal noise, mip-pyramid selection, energy-preserving
  Oren–Nayar and other pbrlib lobe models remain unmodelled.
  OpenPBR now also models its graph-derived coat estimates and attenuation factors with range
  proofs and exact vectors, but complete lobe responses and native parity remain open. `Bsdf.lean`
  formalizes selected analytic BSDF, EDF and VDF equations and pointwise invariants, but does not
  model hemispherical integration, energy compensation, or renderer sampling algorithms. The
  Henyey–Greenstein formula is certified only on its nonsingular physical domain; these PBS
  equations have not yet been replayed against LightRT or LightUSD implementations.
- Texture address maps, one-dimensional closest/linear/Catmull-Rom cubic kernels, and rectangular
  2D image sampling over exact rationals are defined. The 2D model records top-down image rows,
  MaterialX's lower-left UV origin, independent U/V address modes, and constant-mode default
  behavior. `sampleImage2DGrad` models LightRT's current derivative policy: point filtering up to
  one texel per axis, then bounded 4×4 footprint supersampling. `TextureMipRounding` models
  round-down/up mip dimensions and level counts with positivity proofs and odd-dimension checks;
  exact box-filtered pyramids and trilinear sampling with clamped LOD are also modeled. MaterialX
  does not mandate either mip policy. The spec
  names `cubic` but does not define its reconstruction kernel; LightRT chooses Catmull-Rom as an
  implementation detail. `LEAN-501` records that the choice cannot be claimed as uniquely
  specified behavior.
- No bound on the range of Perlin noise is proven (the reference's normalization constants are
  described as experimentally calculated).
- General finite-range IEEE binary32 evaluation is outside the model; the rotation modules
  separately prove unbounded-exponent rounding error bounds. Vectors carry exact rationals and the
  consumers compare with a stated tolerance.

## Conventions

See `AGENTS.md` at the repository root: `SPEC:` / `CLAIM:` / `SPEC-ISSUE:` docstring tags,
`Str = List Char`, exact rationals, no `sorry` and no `native_decide`.

## Active anisotropic and film energy continuation

[`anisotropic-energy.md`](../../doc/validation/anisotropic-energy.md) records the
proved anisotropic visible-normal measure, Smith normalization, and the remaining
angular/refraction adapters. [`passive-film.md`](../../doc/validation/passive-film.md)
records polarized passive substrates and the standalone 620/550/460-nm native
channel backend. Native conservative BSDF selection and certified compensation
remain incomplete; these results do not certify the existing reference renderer.

## Outward finite scalar operations

[`finite-enclosures.md`](../../doc/validation/finite-enclosures.md) records the
complete finite square-root rounding proof and accepted real-result enclosures
for add/subtract/multiply/divide/sqrt, with native model replay and directed MPFR
checks. These primitives are groundwork for certified integrals, not completed
albedo/compensation certificates.
