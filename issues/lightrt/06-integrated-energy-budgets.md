# Compensated OpenPBR layers can exceed hemispherical energy

Status: local, unsent implementation finding. Renderer behavior is unchanged.

The converged `integrated_energy_native` test reproduces the same results in
LightRT and LightUSD's vendored source. A unit-red OpenPBR metal at roughness 1
and view cosine 0.05 integrates to 1.028771 without coat. A coated Lambert-base
case (roughness 0.7, metalness 0, coat weight 0.6, view cosine 0.5) integrates to
1.003626 in red. The test's paired quadratures converge within 5e-4.

The current compensation multiplier is outside the proved single-scatter GGX
bound. The coat throughput uses a fitted directional-albedo term; its sum with
the actual integrated coat response can exceed one by 0.005033. Accordingly,
individual raw-lobe proofs cannot establish conservation of this native stack.

The additional base-budget diagnostic tests a sufficient attenuation condition;
its failure does not by itself prove excess energy, particularly when metalness
has already reduced the underlying diffuse. Keep that distinct from the measured
full-energy violations above.

Reproduction, parameter coverage, tolerances and the explicit finding registry
are documented in [integrated-energy.md](../../doc/validation/integrated-energy.md).
This draft does not propose changing renderer physics or clamping the output.
