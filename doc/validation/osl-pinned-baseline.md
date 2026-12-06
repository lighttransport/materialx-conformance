# Restored pinned OSL baseline and extended probes

A fresh isolated build uses OSL `9daade09ea55c08aa0e0437f03a275dc3af52219`,
MaterialX `9176de82`, OpenImageIO v3.2.2.0 and OpenColorIO v2.5.2. The existing
`scripts/setup-osl.sh` built all tools, dependencies and the MaterialX driver in
a temporary prefix. Shared MaterialX/OSL sources and system packages were not
modified. A fresh `read_exr_float` was compiled from the repository source.
Tool/executable/source SHA256s and settings are retained in
`/tmp/mtlx-osl-verif/reference-manifest.json`; image results and JSON summaries
are in the same temporary prefix. CMake's optional OSL gate is configured to
use the restored install.

All runs use matched tent filters, 128² images, 256 LightRT samples, OSL aa=16,
512² background importance tables, and the existing central mask. The gates
remain masked sRGB RMSE <=0.04 and fitted exposure in [0.7,1.3]. Floating EXRs
are independently rerendered and checked for nonfinite channels everywhere.
Linear EXR metrics below are additional diagnostics, not the sRGB gate metric.

## Four-material baseline

Both uniform white and the public table-mountain HDR baseline pass all four
image gates. All compared EXRs are finite.

| Material | White exposure | White sRGB RMSE | HDR exposure | HDR sRGB RMSE |
| --- | ---: | ---: | ---: | ---: |
| OpenPBR default | 0.992175 | 0.007681 | 0.993202 | 0.011463 |
| OpenPBR car paint | 1.001910 | 0.012265 | 0.995495 | 0.010003 |
| OpenPBR pearl | 0.798759 | 0.026191 | 0.890812 | 0.032298 |
| Standard Surface glass | 0.929690 | 0.005891 | 0.922830 | 0.022132 |

These passes do not establish radiometric parity. White pearl's linear EXR RMSE
is 0.042064. HDR linear RMSEs are 0.026214, 0.847356, 0.136028 and 0.237960;
the separate HDR linear exposure fits for car paint and glass are 2.511791 and
1.496718. Clipping, exposure fitting, Monte Carlo variance and implementation
mismatches must not be collapsed into a claim of absolute-radiance agreement.

## Extended probes and retained failures

The 13-case set toggles pearl film/subsurface, transmission IOR weight and
roughness, a colored/darkened coat, and fuzz with and without coat. In uniform
white, six reference-mode cases fail both RMSE and exposure (12 gate violations).
The retained `--ms-dielectric` diagnostic places all exposure fits inside the
range but the same six cases still fail RMSE. It is **not conservative mode** or
certified compensation. Under HDR, reference mode has eight RMSE failures and
one exposure failure. Logs are retained; no threshold was relaxed.

| White case | Reference exposure / RMSE | MS diagnostic exposure / RMSE |
| --- | ---: | ---: |
| Rough glass | 1.559673 / 0.075935 | 1.126764 / 0.060015 |
| Coated glass | 1.534095 / 0.060137 | 1.179070 / 0.045375 |
| Fuzz 0.8, no coat | 1.554301 / 0.059828 | 1.111802 / 0.056044 |
| Fuzz 0, coat 0.7 | 1.565468 / 0.083637 | 1.262752 / 0.055867 |
| Fuzz 0.8, coat 0.7 | 1.545058 / 0.079336 | 1.267737 / 0.059477 |

## Unfitted furnace and film evidence

Central-disc, unclipped mean intensity under unit white is 0.883054 OSL versus
0.999780 LightRT for smooth glass, and 0.881764 versus 0.559548 for rough glass.
Rough LightRT's median is 0.528343, p99 is 1.076324 and maximum is 31.973261.
A large individual pixel is not a hemispherical energy violation proof; the
mean/tail discrepancy shows why exposure fits and low-sample images cannot
replace certified BSDF integrals. The isolated native energy tests and finite
reserves remain separate requirements.

The film probe reproduces the known reference limitation: film-on/off OSL EXRs
are identical, with or without subsurface, in white and HDR. LightRT's maximum
linear toggle difference is 0.318293 in white and 3.796642 in HDR. Generated OSL
passes `thinfilm_thickness` and `thinfilm_ior`; the pinned BSDL dielectric
implementation does not read them, although its declaration registers them.
No OSL source patch was made. This is a limitation of this reference path, not
proof that native film or every OSL implementation is correct/incorrect.

Conservative-mode comparisons remain pending implementation of that mode,
certified arbitrary-view albedos, joint compensation and numerical reserves.
The passing baselines and failing extended probes are recorded separately.

The HDR MS-diagnostic set also completed: eight RMSE failures, no exposure
failures, and all compared EXRs finite. The 13-case white/HDR sets deliberately
include repeated controls for toggles; their failure counts are not independent
statistical trials. `comparison-summary.json` records all six completed runs.
No reference or native renderer source was patched to obtain these results.
