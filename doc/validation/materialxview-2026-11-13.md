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

All ten cases above are the registered gate: RMSE at most 0.02 and each
absolute channel-mean error at most 0.01. Before the layer correction, the
Standard Surface and OpenPBR specular RMSEs were 0.036158 and 0.036413; the USD
Preview case had RMSE 0.019741 and mean blue error -0.025475. The correction
uses a single view-directional substrate attenuation and the OpenPBR graph's
bounded coat-darkening ratio, including its authored control. The deterministic
white-furnace checks retain their energy bounds and accumulate in double
precision to avoid summation error in the split-lobe check.

Coated OpenPBR materials remain outside the passing gate. The `--strict-coat`
diagnostic uses the same limits with coat weight 0.8, roughness 0.2, and three
coat-darkening values:

| Darkening | Previous RMSE | Current RMSE | Current mean RGB error |
| ---: | ---: | ---: | --- |
| 0 | 0.122926 | 0.022795 | +0.025606, +0.019153, +0.013542 |
| 0.5 | 0.193386 | 0.017628 | +0.019461, +0.014590, +0.010184 |
| 1 | 0.266968 | 0.013218 | +0.013506, +0.011223, +0.008353 |

Each case fails at least one strict limit; these are diagnostic findings, not
passing conformance coverage. Other layered approximations and sampling may
contribute. The reference and implementation use different sphere meshes and
rendering methods; these measurements do not isolate every source of error.

This comparison covers a small controlled region, a uniform environment, and
selected materials, one procedural and one image texture. It does not establish full image, texture, roughness,
layering, transmission, OpenPBR, or OSL parity.
