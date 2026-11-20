# Albedo lookup, rounded scale, and certificate boundaries

The executable Lean model now includes stored binary64 constants, nearest-even
binary64 rounding, lookup guards, eta selection, index arithmetic, table maxima,
and rounded scale computation. This strengthens the conditional arithmetic
lemmas in certified-albedo.md; it does not remove the numerical integration oracle.

| Boundary | Checked result | Remaining obligation |
| --- | --- | --- |
| Binary64 rounding | Finite decoding, nearest-candidate correctness, ties-even, half-ULP and signed bounded-error theorems | Compiler correctness and full exceptional arithmetic are outside this finite core |
| Lookup axes | Actual rounded endpoints satisfy the product budget; floors construct covering cells | Extra safety guard proved equivalent to native negative-index fallback on valid promoted inputs |
| Eta selection | Last-match semantics and selected installed-slab coverage | Selected-slab coverage now handles arbitrary finite rational eta; exceptional bit inputs fall back |
| Installed data | All 16384 entries in [1/2,1]; valid executable accesses equal original concrete entries | Numerical albedo enclosure is still OracleHolds |
| Successful lookup | Oracle cell bound transfers through executable maxima | Physical integrand identification and upstream parameter-rounding connection |
| Rounded scale | Stored reserve covers addition and reciprocal rounding; capped/fallback scales equal one | Native lobe evaluation, scaling of separate lobes and accumulation errors |
| Integral certificates | Uniform parameter/UV geometry, certified phase bands, physical response ranges, exact leaf integration and UVP1 replay | Transport identity to the table's physical albedo, all useful installed-cell certificates, finite/native evaluation errors |

`installed_rounded_scale_real_energy` composes the installed lookup and actual rounded
scale model for real-valued physical energy, a table oracle and an
independent single-scatter bound. It does not certify the C computation of that
energy or the full renderer response.

## Reproducible native replay

Build `lake build mtlxspec-albedo-lookup`, then run:

```sh
python3 tests/albedo_lookup_native.py \
  --source /path/to/lightrt/examples/mtlxrender \
  --lean-checker verif/lean/.lake/build/bin/mtlxspec-albedo-lookup
```

The CTest gate `albedo_lookup_lean_native` generates fresh rows from the same
executable definitions used in proofs. Current coverage is 583 endpoint/floor
rows, 2779 complete lookup rows, 2779 rounded-scale rows 7137 exact promotion encodings, all 16384 installed-cell centres for both lookup
and rounded scale, and 87352 independent Python-reference lookup cases. Comparisons are exact. The C probe includes the
actual bsdf.c and calls cert_albedo_upper and cert_dielectric_scale. These are
sampled correspondence checks, not compiler or all-input equivalence proofs.

## Certifier fixes

Parameter cutoffs previously clipped partial cells while the header advertised
full cells. Partial cells now fall back. Eta sums/differences and non-dyadic grid
endpoints now use exact rational construction with outward binary64 correction.
The default 64-cell grid and installed slab endpoints retain their domains;
installed headers were not regenerated. Seven regression tests cover these cases.

No useful installed cell has yet been replaced by fallback. No installed cell
has yet been discharged by the new Lean certificate path. Existing Python/GPU
summary JSON is not a checked proof witness.

## Extreme grazing and a prepared native patch

Public conservative bsdf_eval can overflow to infinite RGB near the smallest
positive binary32 grazing cosines. The workspace patch
`patches/lightrt-conservative-finite-response.patch` caps only explicitly
conservative double responses at FLT_MAX before conversion. It is prepared and
tested in an overlay; it has not been applied to the external LightRT checkout.
A 300-case sweep fixes 13 conservative overflow cases while preserving tested
reference outputs bit-for-bit. `AlbedoFiniteSaturation` proves pre-rounding
integral monotonicity, finite saturated conversion and its global rounding bound.
The post-rounding lobe integral still requires a numerical error proof.

## Outgoing solid-angle energy and lobe casts

`AlbedoOutgoingPower` proves that the ideal GGX reflection and Snell
transmission kernels integrate to the installed visible-normal albedo for
positive view cosines up to one, positive roughness, and positive IOR.
The regular transmission branch uses the image of the active slope domain.
The matched-index branch has a separate outgoing atom in direction
`-view`. The proof accounts for TIR, rejected hemispheres, and the
zero-density part of the half-vector slope domain.

For the proposed LightRT overlay, `matched_grid_clamped_mixture_glass_upper`
bounds the expected film-free matched sample per channel by its clamped
glass weight. The model uses the actual 24-bit glass selection mass and
clamps tint and downstream attenuation to passive factors. It moves the
rounded sample factor one binary32 step toward zero if multiplying by the
selection mass exceeds the glass weight. The native regression exercises
this correction with a subnormal weight.

The native extraction arithmetic can still assign the opaque diffuse
component a weight of one alongside a positive subnormal glass weight.
Lean verifies that downward capping the decoded opaque allocation at
the remaining weight restores the shared unit budget. The resulting
outgoing-energy theorem requires a bound on the native opaque response
by that capped allocation.

For a constant Lambert channel, Lean also verifies the coefficient
step. LightRT's stored reciprocal-pi constant is below the exact
reciprocal, but nearest rounding of a product can still exceed the
share after integration. Rounding the coefficient downward against
the exact product, then integrating over the outgoing cosine measure,
keeps it within the guarded opaque share. The guarded Lambert model
and matched atom together fit the unit material budget.

`AlbedoOutgoingCastBudget` bounds the final two saturated binary32 lobe casts
by `(1 + 2^-24) * E + 2 * π * 2^-150`, where `E` integrates the finite
nonnegative pre-cast responses against cosine-weighted solid angle. This
isolates the cast contribution. Bounds for native direction preparation,
Fresnel and masking, scale application, and final accumulation are still
needed to discharge the full reserve.

For regular transmission, the Snell image of the active slope domain is
measurable. Dividing the ideal outgoing power by the positive chart cosine
converts it to a response against the outgoing cosine measure. Lean proves
measurability and nonnegativity for both concrete lobes on their integration
domains. The finite ideal power integral gives integrability, and the
reflection integral and transmission integral on the Snell image sum to
the visible-normal albedo.

`AlbedoNativeReserveBudget` integrates one-sided, almost-everywhere pre-cast
error envelopes separately for reflection and transmission. Each hemisphere
contributes π times its uniform additive error. A combined envelope of at
most one eighth of the stored reserve therefore consumes at most half of
that reserve. On the uncapped branch, the bound composes with saturation
and the final casts when the ideal lobe integrals are bounded by the
accepted cell upper bound. Applying this result to native evaluation
requires proving the envelopes and integrability for the actual lobes.
The guarded-scale proof composes the regular branch with the exact ideal
response integrals. For matched index, the continuous ideal reflection
vanishes and the ideal power is a single transmission atom. The guarded
budget charges the atom's pre-cast error and binary32 rounding once. Any
residual native continuous reflection pays a cosine-weighted error and cast
budget.

For exact matched index, the proposed conservative LightRT overlay and
Lean guarded film-free reflection evaluator use zero Fresnel directly.
This avoids the grazing cancellation case where the raw schedule gives
one at cosine `2^-30`. The overlay gate checks the correction and the
reference-mode output on the same prepared inputs.

The atom bound assumes a guarded, saturated scalar transmission response.
LightRT's rough evaluator accepts only
`fabsf(eta - 1.0f) > 1e-4f`, and the sampler uses the same gate for its
rough PDF and certificate scale. For nonnegative finite binary32 IOR
ratios, Lean proves that the skipped interval is exactly the inclusive
encoding range `0x3f7ff973` through `0x3f800346`. The proof accounts for
the rounded subtraction and the stored `1e-4f` literal. At and near matched
index the sampler still computes refraction, masking and throughput with
native arithmetic. For ideal arithmetic on the selected interval, Lean
bounds the Snell coefficient by `1/64` and each transmitted component's
displacement from the antipodal view by `1/60` when the discriminant is
nonnegative. A view normal component above `1/60` then guarantees ideal
transmission into the lower hemisphere. Ideal incidence at or above `1/32`
gives a discriminant of at least `1/2048`. The checked binary32
discriminant is at least `1/4096` when its combined preparation and
evaluation error bound fits `1/4096`. This latter theorem requires a
successful roundoff certificate. The discriminant and normalized
direction checkers accept exact match when their sign and length checks
succeed. The regular outgoing density still requires a non-matched index.
Native bounds for sampler preparation and throughput remain open.

The public evaluator dispatches reflection and transmission by outgoing
hemisphere. Within its upper-hemisphere response, the final channel
addition tree is `(diffuse + specular) + (sheen + coat)`. For finite
nonnegative decoded inputs whose exact sum is at most `1 - 2^-23`,
Lean proves that the three binary32 additions produce a finite channel
in `[0, 1]`. The integrated dielectric budget alone supplies no such
pointwise premise. A second theorem bounds the integrated addition tree
using two relative binary32 rounding factors and an absolute subnormal
term proportional to the hemisphere mass. It assumes integrability and
requires the three exact additions to stay below the binary32 overflow
threshold almost everywhere. For finite inputs with nonnegative pair
sums, a decoded total at most half the maximum finite binary32 value
suffices for all three additions. For measurable decoded and rounded
channel responses, that same bound also yields integrability. Both guarded scale branches leave at least
`1/4096` of integrated headroom after the modeled lobe casts. That
margin absorbs the final addition bound when the post-cast budget covers
the inputs to the tree and the separate transmission return. The
split-path theorem applies the accumulation bound to reflection and adds
the nonnegative transmission term directly. Earlier lobe additions and the complete material
energy proof still need bounds.

## Untrusted witness transport

The certifier's optional `--witness-dir` exports version-2 JSON with exact dyadic
split topology, explicit leaf domains, parameter intervals and numerical ranges.
`check-albedo-witness.py` checks exact domain/coverage and weighted accounting,
and `--partition-out` exports only rational UVP1 topology. Numerical leaf claims
are discarded in that export. The Lean `mtlxspec-albedo-partition` reader checks
structure/area but explicitly does not certify physical ranges.

## Checked uniform physical integral path

`AlbedoUniformGeometry`, `AlbedoUniformResponse`, `AlbedoUniformCell`,
`AlbedoUniformBudget` and `AlbedoUniformPartition` now provide a computable
producer over nonzero-width mu/alpha/eta boxes. Existing certified azimuth
enclosures cover every phase within each UV interval. Expressions identify the
actual cap half vector, incidence, reflection, raw Snell transmission and joint
Fresnel/Smith response. The physical response is measurable. Exact rational
leaf areas and the partition theorem bound its whole unit-square integral.
The Snell root handles wholly TIR boxes by the proved real sqrt/clamp identity.
Unresolved leaves can use the proved analytic [0,1] bound, including the
degenerate cap edge; this does not replace an installed table entry.

Build `lake build mtlxspec-albedo-geometry mtlxspec-albedo-uniform-integral`.
The CTest `albedo_uniform_geometry` compares a nonzero-width accepted box with
153 independent geometry/response samples and checks exact leaf-area accounting.
Sampling is regression evidence; uniform coverage follows from the Lean proofs.
`AlbedoUniformExample` additionally proves numerical checker acceptance by
`decide +kernel`, verifies positive width in all three parameter intervals, and
derives a response upper bound of 1/2 throughout one small UV rectangle.
This example is imported by the root and covered by the axiom audit.
The expanded checkpoint audit covers 8462 theorems (2281 private) in 323 modules,
with only `Classical.choice`, `Quot.sound` and `propext`.

Unlike the structure-only reader, `mtlxspec-albedo-uniform-integral` recomputes
physical bounds from UVP1 topology. Its arguments are the path, six decimal
binary32 endpoint encodings (mu lower/upper, alpha lower/upper, eta lower/upper),
and an exact upper-bound numerator/positive denominator. Prefix `--bounds` and
omit the last two arguments to print the recomputed enclosure. Invalid, nonfinite
or reversed endpoint boxes reject. The analytic fallback requires a strictly
positive mu lower endpoint and a nonnegative eta lower endpoint.

`AlbedoMeasureIdentity` identifies the checked ideal cap response integral with
`visibleNormalAlbedo`, defined against the actual VNDF visible-normal measure.
It covers normalized Snell masking and null endpoint boundaries. Native finite
lobe arithmetic and outgoing solid-angle correspondence remain separate.

The saved `verif/lean/certificates/albedo/eta1-alpha32-mu32.uvp` now gives a first
full-domain executable acceptance: 4096 leaves produce upper 0.988044879 for the
entire mu/alpha cell `[32/64,33/64]²` and the full installed eta slab around 1.5,
below its stored entry 0.993357003. `albedo_uniform_installed_cell` replays this
against the current header and checks parameter-domain coverage. The numerical
acceptance from this older executable is regression evidence. The separate
root-imported `AlbedoCertificates.Cell1_32_32` now kernel-checks a pruned rational
certificate: 28 retained UV leaves prove upper `1017/1024` below the unchanged
stored entry `16665765/16777216`. `AlbedoCellOracle` binds its theorem to the exact
installed closed mu/alpha cell and stored dyadic eta slab. This numerical result
and its ideal VNDF interpretation are covered by the root axiom audit.

The rational path checks untrusted operation and phase bounds using exact
rational inequalities (`RationalRangeWitness`, `RationalAzimuthWitness`), then
composes leaf/partition integrals (`AlbedoRationalWitness`). Invalid supplied
bounds reject; explicit omitted optional ranges use the proved analytic unit
bound. CTest checks malformed witnesses and mutated exported data. The first
installed module takes about 40 seconds and 7.54GB peak to kernel-check; further
search and storage scaling is needed before the full table can be certified.

All 14139 useful installed entries remain unchanged. At the current checkpoint, 14095 still await kernel
integral certificates. None intersects mu=0 or alpha=0. The complete installed
oracle, native finite transport/error budget and final renderer composition
remain open.

The adjacent cells `(eta,alpha,mu) = (1,32,31..34)` now all have root-imported
kernel proofs. `AlbedoCertifiedStripScale.certified_strip_rounded_scale_energy`
composes them with the actual modeled rounded lookup/scale for
`31/64 < mu < 35/64`, `32/64 < alpha < 33/64`, and the full installed eta slab
around 1.5. It handles successful rounded axes and fallback outcomes and derives
the single-scatter budget from the defined physical VNDF albedo. Its bit-input
wrapper includes exact finite binary32 promotion. These two strip theorems
require no numerical table-oracle hypothesis. They still bound ideal VNDF
energy, with native finite lobe evaluation outside the result.

`certificates/albedo/installed-manifest.json` records all 14139 useful entries,
exact upper rationals, grid domains and stored eta slabs. At the current
checkpoint, thirty-nine root-imported proof modules cover 44 distinct useful entries.
The inventory gate checks
data/import drift; kernel compilation and the axiom audit establish proof
acceptance. Candidate search alone never marks a cell discharged.

The fifth certificate, `AlbedoCertificates.Cell1_63_63`, checks 235 retained
loss-form leaves in the high-roughness cell. Generated certificate datasets are
noncomputable proof artifacts; the normative table and generic validators remain
computable. This removes unused runtime initialization: each certificate emits
about 4 KiB of C rather than 8–102 MiB. It does not remove kernel checking: the
high-roughness proof still takes about 314 seconds and 14.66 GiB peak owned RSS.
The original monolithic eta0 check exceeded the 18 GiB limit. Its 751-leaf
replacement passed in 24 shards. The eight-cell high-roughness region also
passed in 12 shards, with two cells already covered individually.

`AlbedoCertifiedCellScale` now generalizes the composition to any accepted
installed cell with positive in-range indices. It handles rounded lookup
fallbacks and exact finite binary32 promotion on the cell's open mu/alpha
interior and full stored eta slab.
`AlbedoCertifiedHighRoughScale.certified_highrough_rounded_scale_energy`
instantiates this for eta1/alpha63/mu63 without a numerical oracle hypothesis.
The bound remains for ideal VNDF energy; finite native lobe evaluation is open.

`AlbedoUsefulCellScale` proves that the global composition needs certificates
only for installed entries below one. A compensating lookup implies every
selected entry is below one; fallback outcomes use the independent VNDF unit
bound. `UsefulInstalledAlbedoCertificates` states that remaining finite family
of obligations explicitly. At the current checkpoint, 44 of 14139 useful
entries have accepted certificates. Both rational-input and finite-bit-input composition
theorems retain this explicit hypothesis.

The axiom audit also compares source modules with the actual imported
environment and rejects an omitted model. A deliberately unimported temporary
source was rejected, then removed; no current model is omitted.
