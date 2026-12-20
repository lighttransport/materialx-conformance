# EXT-006 experimental LightBSDF Wave

Use nanometers throughout. For wavelength λ set k = 2π/λ and phase variance
g = (k σ (a+b))² for RMS height σ and positive direction cosines a,b.
The coherent fraction is exp(−g). At the mirror use b=a.
For tangent sum u and correlation length L set t = (L/λ)² |u|².
The projected density is (L/λ)² kc(t)/π, kc(t) = 1/(1+t)².
Its full-plane radial CDF is t/(1+t). Reject draws outside the projected disk.
This follows EGS 2026 [Avolio et al.](https://doi.org/10.2312/egs.20261011)
Eqs. 2–7 with KC exponent 3, cycles per length for the PSD and radians for phase.

Reserve B=1 for metal. For the coat take the smaller of the ordinary weighted
reflection upper bound and one minus the skin strip transmission in each lane.
Let d(a)=min(B(a), w F(a) exp(−(2kσa)²)), with w=1 for metal or coat weight.
Add mirror mass d(a) and multiply projected density by
min(w F(v·h) (1−exp(−g)), B(a)−d(a), B(b)−d(b)).
This cap is an engineering correction to Eq. 7. Its symmetry preserves reciprocity.
The integral is at most B(a) because the disk has mass at most one.
Discarded energy is lost. Never renormalize just one side of the BRDF.

## CPU contract

Load the experimental node with EXT-004. Pass its six additional inputs as
LbsWave in declaration order to lbs_wave_eval and lbs_wave_sample
in LightRT examples/mtlxrender/lightbsdf_wave.h. Binding is manual.
Use normalized exterior directions, 380–780 nm and uniform draws in [0,1).
Lengths are at most 1e6 nm, L positive and σ nonnegative. For opaque pure
uncoated metal replace the entire metal response. For nonmetallic coated KSkin
replace only outer reflection. Transmission, fluorescence and unsupported
mixtures use legacy shading. The ordinary surface and skin calibration stay unchanged.
The proposal weights are 1 for legacy, t/2 each for mirror and diffraction,
normalized by 1+t, where here t denotes the selected wave weight.
The continuous wave proposal uniformly selects one spectral lane.
A delta sample carries discrete probability. Other PDFs use solid angle.

## Reference and limits

Run lightusd-assets spectral/scripts/wave_ghs.py with NumPy and SciPy.
The normalized KC characteristic function is x K₁(x). Invert
exp(g(x K₁(x)−1))−exp(−g) by radial quadrature. This sums all positive
Poisson orders analytically, using variance to power m for order m as
implied by Eq. 3. There is no Poisson truncation. The numerical transform
still has cutoff and quadrature errors. The GGX identity uses Eq. 11's
near-mirror substitution only. Artist roughness cannot identify σ and L.

Lean LightBsdfWave checks the radial derivative, CDF inverse and tail,
GGX algebra, coherence bounds, wavelength ordering, Poisson mass and partial
sums, finite group convolution and finite and continuous energy bounds, grazing limit and coat mixing.
The latter assume a subprobability density or partition and valid layer budgets.
Continuous change of measure, the correspondence to compiled code and the
full KSkin composition are outside these proofs.

## Validation

Compile tests/lightbsdf_wave.c per its first line. An optional PPM filename
renders legacy and wave columns, metal above skin, at 650/550/450 nm.
With 100000 samples at 550 nm the integrated energies were

| Surface | μ=1 | μ=0.5 | μ=0.01 |
|---|---:|---:|---:|
| Metal | .715451 | .778871 | .993517 |
| KSkin | .245946 | .301736 | .813069 |

All six sample means agreed within five standard errors plus 0.0001.
The existing skin and spectral CPU suites passed. Synthetic mirror sweeps
covered 6765 combinations of interface, height, wavelength, angle and length.
For metal F0=.8, L=1000 nm, λ=550 nm at normal incidence the continuous
SSA/GHS peaks were .26645/.23386 at σ=27 nm and .84177/.03465 at 138 nm.
Keep SSA experimental, especially once g approaches one. The isolated
dielectric sweep does not model volume redistribution or validate skin
statistics. No measured PSD or photograph comparison is claimed.

Run scripts/check-lightbsdf-wave.py with the same Python environment and
the sibling assets checkout. All 528 off-mirror reciprocal pairs agreed
exactly in double precision using synthetic endpoint budgets.
