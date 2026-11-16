# Normalized local NDF power certificate

The geometry-aware checker encloses the joint projected power evaluated at the
unit-clipped normalized local half-vector cosine. It enlarges every accepted
scalar cosine box by the proved `2^-17` normalization error before evaluating
the generated power/density interval program. Unresolved stages keep their
original analytic cell mass. The same enclosure covers the ideal normal-view
power and the finite normalized-cosine response for every azimuth word.

`NdfGeometryInput`, `NdfGeometryCell`, `NdfGeometryFactory`, and
`NdfGeometryFactor` prove measurability, cell containment, fixed partition
containment, width acceptance, upward conversion and the shared-factor budget.
The final rounded scalar multiplication uses the existing `2^-23` reserve.
The input enlargement is not an additional radiometric reserve. Finite radial
word averages and the product law of two uniform words satisfy the budget;
this does not assert independence of successive PRNG states.

Native APIs in `verified_direction.{c,h}` provide normalized-cosine joint
power, cell bounds, a checked factory and a factor entry point that recomputes the
factory before deriving compensation. `verified_normal.{c,h}` exports the
existing derived scalar cell range and exact unit dyadic encoding. The old
scalar factories are unchanged and their bounds must not be substituted for
the new geometry bounds.

For alpha=1 and eta=0.5 the native depth-15 preflight rejects width acceptance;
depth 16 accepts. The full exact Lean recomputation and optimized/UBSan native
recomputation are separate checks. The fast replay covers 384 power points
and 90 cells in both source trees, including unresolved stages. Unsupported
rounding modes and invalid domains are rejected without modifying FP state.

This is local isotropic normal-view joint power. World frames, outgoing
reflection/refraction, the complete finite BSDF/PDF, separate nonnegative R/T
allocation, arbitrary-view anisotropy, and renderer selection remain open.
Neither the existing scalar helpers nor this factory activates a conservative
renderer mode.

`SharedAllocation` adds a separate accepted-result theorem: two finite
nonnegative branch weights use the same downward interval factor; their exact
sum is at most a supplied finite power budget, and each is at most its common
factor times its original weight. Native `mtlx_vf_allocate_shared_power` mirrors
that checker. It explicitly rejects unresolved/degenerate cases. Its 634-row
replay accepts 266 cases and agrees in both trees under optimized/UBSan builds;
independent rational checks confirm the sum and individual inequalities.
This helper is not yet connected to the physical reflected/transmitted BSDF,
and rejection is not a proved single-scattering renderer fallback.

Final exact depth-16 result is
`[231871855863208,231920920883806]/281474976710656`, width
`0.00017431396982914293`. All 65,536 Lean cells agree exactly with both native
trees under optimized/UBSan builds. There are 22 fallback cells. Depth 15 gives
`[231861508234538,231931262416030]/2^48` and fails the width gate (11 fallback
cells). No scalar-certificate substitution was used.

The all-target build passed; 23 selected regression gates and the final six
build/audit/new-check gates passed without skips. The final root audit covers
3,880 theorems (413 private) in 136 modules with only Classical.choice,
Quot.sound and propext. Both product builds and eight LightUSD CPU integration
tests pass. Native make tests and 26 default goldens pass at unchanged 0.02
tolerance. Previous llvmpipe Vulkan parity failures remain unresolved.
