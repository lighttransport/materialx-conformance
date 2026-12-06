# Passive thin-film channel continuation

The conservative renderer policy uses independent channel wavelengths 620, 550 and
460 nm. It is deliberately separate from the reference MaterialX CIE-fit Airy RGB
approximation. `passive_film.{c,h}` now implements that standalone channel model
in LightRT and LightUSD's vendor directory, and compiles under the same strict
source policy as the finite graph-math backend. **It is now selected by
`--energy-mode conservative` only**: the renderers inject the function through
`bsdf_set_conservative_film_fn`, so the BSDF has no link dependency on the strict
film source for reference-mode/test targets. Reference mode is unchanged bit for bit.
When the passive model rejects its inputs, it fails closed to full reflection, which
cannot create energy; the fitted film compensation of the diffuse attenuation is
clamped to [0,1] in conservative mode as well.

Verification (2026-11-18): `film_energy` now runs a conservative pass with the injected
model; over both interface sides, three film thicknesses and four view cosines its
maximum albedo is 0.99812, below the unit gate. LightRT native `make test` and 26/26
default goldens pass at the unchanged tolerance (reference mode is bit-identical), and
its standalone CMake build links the new test source. LightUSD's rebuilt `lusdrender`
passes 8/8 focused film/energy/furnace/OpenPBR-parity gates. No native gate or
tolerance was changed; GPU parity remains outside this check.

The exact real/complex proof modules `ThinFilmPassivity` and `ThinFilmSubstrate`
cover passive outgoing normal roots, Snell's invariant, s and p admittances,
propagating and stable evanescent transfer matrices, positive incident reflection
denominators, reflected power in [0,1], and unpolarized averaging. The physical
p-admittance equality excludes the critical q=0 point; critical optical limits
and their complete native connection remain separate obligations. At the film-module checkpoint, the registered
root build and isolated axiom audit passed (2,649 theorems in 67 modules, only
Classical.choice, Quot.sound and propext).

The native implementation computes nonnegative real admittance from the positive
transfer identity, uses tanh for evanescent films, avoids cancellation in grazing
normal wave numbers, preserves the air-film no-effect intensity limit, and returns
failure without changing output on unsupported inputs/arithmetic. Its API accepts
positive finite cosine/IOR, nonnegative extinction and thickness. Exact tangent
incidence is excluded. A final floating-point reserve clamps the admitted power
fraction to [0,1]; this does not establish a complete native transport energy proof.

`passive_film_native` compares each backend with an independent mpmath-140 Fresnel
amplitude calculation (interface amplitudes and complex phase propagation, rather
than the implementation's transfer formulas). Each source passes 1,710 channel
checks with maximum error about 2.978e-8 and 1,500 finite-exponent stress films.
Stress tests establish observed range/stability, not physical phase accuracy at
arbitrarily huge thickness/IOR. Invalid inputs preserve the caller output. Native
compiler/libm accuracy and the final BSDF/power/Jacobian integration remain outside
these standalone tests and exact admittance theorems.

The later final corrected gates pass 7/7 without skips, including the mandatory
mpmath test. `MPMATH_PYTHON` selects the interpreter; full-suite mode passes
`--require-oracle` so an unavailable oracle is a failure rather than a skip.
