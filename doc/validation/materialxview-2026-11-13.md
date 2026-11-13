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
| Standard Surface, default specular | 0.036158 | -0.016693, -0.032256, -0.050699 |
| OpenPBR, default specular | 0.036413 | -0.016977, -0.032707, -0.050934 |
| USD Preview Surface, IOR 1 | 0.019741 | -0.010782, -0.019674, -0.025475 |

The first seven cases are the registered gate: RMSE at most 0.02 and each
absolute channel-mean error at most 0.01. The last three currently fail those
limits and are reproducible with the harness's `--strict-specular` option. They
are a known discrepancy, not passing conformance coverage. LightRT's legacy
BSDF applies separate incoming and outgoing Fresnel attenuation to diffuse,
while the MaterialXView graph uses its top closure's directional throughput;
other differences in BSDF approximation and sampling may also contribute. The USD Preview Surface mismatch has not yet been isolated.
An experimental removal of the incoming attenuation made the existing coated
white-furnace case exceed unity (1.044214), so it was reverted. Correcting this
requires modeling the complete layered response and retaining the energy tests,
not merely relaxing a threshold.

This comparison covers a small controlled region, a uniform environment, and
selected materials, one procedural and one image texture. It does not establish full image, texture, roughness,
layering, transmission, OpenPBR, or OSL parity.
