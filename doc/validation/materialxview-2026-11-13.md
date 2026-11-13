# Independent MaterialXView comparison, 2026-11-13

MaterialXView was built from the local MaterialX 1.39.6 checkout at `9176de82`.
The test renders valid MaterialX documents with its OpenGL shader generator on a
private Xvfb display and compares the resulting 8-bit sRGB captures, decoded to
linear RGB, against LightUSD's CPU path-traced float PFM images. Both see a
uniform unit-radiance environment and a perspective sphere. The viewer uses
MaterialX's `resources/Geometry/sphere.obj`; LightUSD tessellates a USD Sphere.
The central 40-pixel diameter crop avoids silhouette and tessellation differences.
The reference scene uses a 64x32 RGBE map and matching constant irradiance map;
small 4x4 textures produced invalid viewer sampling on this setup. Viewer capture
is quantized to 8-bit; the LightUSD render uses 1,024 samples and one bounce.

| Material | linear RGB RMSE | mean RGB error (LightUSD minus reference) |
| --- | ---: | --- |
| Oren–Nayar, roughness 0 | 0.003590 | -0.001589, -0.002042, +0.002701 |
| Standard Surface, diffuse only | 0.004299 | -0.001578, -0.002022, +0.002732 |
| OpenPBR, diffuse only | 0.003691 | -0.000805, +0.000123, +0.002701 |
| Standard Surface, constant emission | 0.002174 | -0.001558, -0.001982, +0.002798 |
| Position-driven emission | 0.002089 | +0.000337, +0.000369, -0.000211 |
| 3D noise-driven emission | 0.001785 | +0.000379, +0.000379, +0.000379 |
| Position-mapped gradient texture | 0.001554 | +0.000220, +0.000202, -0.000928 |
| Standard Surface, default specular | 0.003451 | -0.000245, +0.000639, -0.001356 |
| OpenPBR, default specular | 0.003051 | -0.000539, +0.000169, -0.001620 |
| USD Preview Surface, IOR 1 | 0.002800 | -0.001265, -0.000640, +0.003076 |

The cases above and the four coated cases below are the registered gate: RMSE
at most 0.02 and each absolute channel-mean error at most 0.01. Before the layer correction, the
Standard Surface and OpenPBR specular RMSEs were 0.036158 and 0.036413; the USD
Preview case had RMSE 0.019741 and mean blue error -0.025475. The correction
uses a single view-directional substrate attenuation and the OpenPBR graph's
bounded coat-darkening ratio, including its authored control. The deterministic
white-furnace checks retain their energy bounds and accumulate in double
precision to avoid summation error in the split-lobe check.

OpenPBR's coat-relative IOR and coat-dependent base roughness are now modeled
and applied only to OpenPBR materials. For coat weight 0.8 and roughness 0.2,
the three darkening inputs now pass the reference limits:

| Darkening | Before remap RMSE | Current RMSE | Current mean RGB error |
| ---: | ---: | ---: | --- |
| 0 | 0.022795 | 0.011253 | -0.000813, -0.000594, +0.000465 |
| 0.5 | 0.017628 | 0.009241 | -0.000860, -0.001163, -0.000771 |
| 1 | 0.013218 | 0.007219 | -0.000717, -0.000535, -0.000481 |

A further low-roughness, non-default-IOR case passes at RMSE 0.007431. The
`--strict-coat` diagnostic also tests two harder cases, which remain outside the
passing gate: inverted IOR ratio gives RMSE 0.012625 and channel means
(-0.006985, -0.010013, -0.014903); high coat roughness gives RMSE 0.009748 and
means (-0.005039, -0.007874, -0.010430). Both exceed the 0.01 channel-mean
limit. The reference and implementation use different sphere meshes and
rendering methods, and other BSDF approximations may contribute.

This comparison covers a small controlled region, a uniform environment, and
selected materials, one procedural and one image texture. It does not establish full image, texture, roughness,
layering, transmission, OpenPBR, or OSL parity.
