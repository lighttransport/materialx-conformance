# Standard Surface and OpenPBR specular layer differ from MaterialXView

Status: reproduced; cause not yet fully isolated. The reference comparison is
limited to a white uniform environment and the central crop of two spheres; it
is not evidence of a general reference mismatch under every lighting setup.

With base color `(0.2, 0.4, 0.6)`, base and specular weights 1, and all other
inputs at their MaterialX defaults, the independent MaterialXView comparison
reports linear RGB RMSE 0.036158 for Standard Surface and 0.036413 for OpenPBR.
The mean errors (LightUSD CPU path trace minus MaterialXView) are approximately
`(-0.017, -0.032, -0.051)` for both. With specular disabled, the same materials
compare within RMSE 0.0043. The reference is an 8-bit sRGB capture, decoded to
linear RGB; LightUSD emits linear PFM with 1,024 samples. See
[the validation report](../../doc/validation/materialxview-2026-11-13.md) for
setup and limitations.

Reproduce with a configured MaterialXView and paths:

```sh
<LightUSD>/scripts/xctest.sh python3 scripts/materialx_view_compare.py \
  --viewer <MaterialXView> --materialx-root <MaterialX> \
  --lusdrender <LightUSD-build>/lusdview_lightrt_c_build/lusdrender \
  --strict-specular
```

The legacy LightRT BSDF attenuates diffuse by Fresnel factors for both incoming
and outgoing directions; MaterialX's genglsl layer combines its base with the
top closure's directional throughput. This is a plausible contributor, but
other approximations are also present. A temporary single-factor replacement
made the coat white-furnace test report 1.044214 at normal view and was reverted.
Investigate the complete layered response and energy compensation before
changing either the renderer or its white-furnace bounds.
