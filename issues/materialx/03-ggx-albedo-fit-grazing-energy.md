# The GGX directional-albedo fit underestimates near-mirror albedo at grazing view

Status: open (upstream reference-implementation finding), 2026-11-16, MaterialX `9176de82`
(`pbrlib/genglsl/lib/mx_microfacet_specular.glsl`: `mx_ggx_dir_albedo_analytic` and
`mx_ggx_energy_compensation`). Not sent upstream.

MaterialX compensates single-scatter GGX energy loss with
`comp = 1 + favg (1 - Ess) / Ess`, where `Ess(mu, alpha)` is a rational fit. For a smooth
surface (alpha -> 0), the exact single-scatter albedo of a mirror is 1, and no energy is lost.
The fit, however, does not tend to 1 at grazing view. At mu = 0.1 and alpha ~ 0:

    r0/r2 = (0.1003 - 0.0630 + 0.2934) / (1 - 0.1765 + 0.2896) = 0.2971
    r1/r3 = (0.9345 - 0.2323 + 0.0142) / (1 + 0.0228 + 0.1308) = 0.6210
    Ess   = 0.918

For a white conductor (F = 1, so favg = 1) this gives `comp = 1.089`. The lobe's directional albedo is
then 1.089, i.e. 8.9% energy is created.

## Evidence

The LightRT CPU BSDF uses the same fit and formula (`materialx_ggx_directional_terms`). A
direct estimate through its sampler (`bsdf_sample`, 2,000,000 samples per case, per-channel
means; the same estimator agrees with converged quadrature to 1e-4 at roughness 0.3 and 0.4)
gives a directional albedo of **1.0884** for white metal (`base_color` 1, metalness 1) at
roughness 0.02 and mu 0.1. That matches 1.089. At roughness 0.3 the overshoot is 1.007. Other
materials whose specular layer uses the same compensation show smaller overshoots at
roughness 0.02: a full coat 1.025, glass with a film exiting 1.022, IOR 2.4 exiting 1.017,
and a white dielectric base with a film 1.015.

## Suggested fix

Make the fit consistent with the alpha -> 0 limit (`Ess -> 1`), refit it with that constraint,
or clamp the compensation so that `comp * Ess_true <= 1`. LightRT keeps MaterialX parity in
reference mode.

## More affected configurations (sampler estimate, reference mode, 1,000,000 samples)

At roughness 0.1, every case is above 1 by more than 3 sigma: coat over white metal 1.0312, sheen over white metal
1.0311, white diffuse base (dielectric specular over diffuse) 1.0204, white subsurface 1.0204,
diffuse with coat 1.0160 (roughness 0.8), diffuse with sheen 1.0158. The layered cases also use the fit
to attenuate the base (`1 - (a f0 + b) comp`), so the base receives more than the top lobe lets
through. LightRT `--energy-mode conservative` drops the fitted factor and attenuates by at least
the sampled lobe albedo. The same cases are then <= 1.0016 (`conservative_sweep`).
