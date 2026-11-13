# USD Preview Surface differs from MaterialXView under uniform light

Status: reproduced; cause not yet isolated. A MaterialX `UsdPreviewSurface`
with diffuse color `(0.2, 0.4, 0.6)`, emissive color `(0, 0, 0)`, IOR 1, and
other inputs at their defaults reports linear RGB RMSE 0.019741 and mean
channel errors `(-0.010782, -0.019674, -0.025475)` between LightUSD CPU path
tracing and MaterialXView, exceeding the per-channel mean limit of 0.01.

The comparison uses a uniform white environment and a central sphere crop;
MaterialXView provides an 8-bit sRGB capture decoded to linear RGB, and LightUSD
provides a 1,024-sample linear PFM. Different geometry tessellations and shading
approximations remain possible contributors. See
[the comparison report](../../doc/validation/materialxview-2026-11-13.md) and
run its harness with `--strict-specular` to reproduce. This diagnostic is not
part of the passing reference gate until the discrepancy is resolved.
