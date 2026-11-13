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
| OpenPBR, diffuse only | 0.003582 | -0.000905, -0.000078, +0.002401 |
| Standard Surface, constant emission | 0.002174 | -0.001558, -0.001982, +0.002798 |
| Position-driven emission | 0.002089 | +0.000337, +0.000369, -0.000211 |
| 3D noise-driven emission | 0.001785 | +0.000379, +0.000379, +0.000379 |
| Position-mapped gradient texture | 0.001554 | +0.000220, +0.000202, -0.000928 |
| Standard Surface, default specular | 0.003451 | -0.000245, +0.000639, -0.001356 |
| OpenPBR, default specular | 0.002986 | +0.000338, +0.000965, -0.000905 |
| USD Preview Surface, IOR 1 | 0.002800 | -0.001265, -0.000640, +0.003076 |

The cases above and the eight coated cases below are the registered gate: RMSE
at most 0.02 and each absolute channel-mean error at most 0.01. Before the layer correction, the
Standard Surface and OpenPBR specular RMSEs were 0.036158 and 0.036413; the USD
Preview case had RMSE 0.019741 and mean blue error -0.025475. The correction
uses a single view-directional substrate attenuation and the OpenPBR graph's
bounded coat-darkening ratio, including its authored control. The deterministic
white-furnace checks retain their energy bounds and accumulate in double
precision to avoid summation error in the split-lobe check.

OpenPBR's coat-relative IOR, base roughness, dielectric Fresnel, directional
throughput and GGX energy compensation are now modeled on the CPU for the
nonmetallic, no-thin-film dielectric base; the coat uses the corresponding
dielectric response. The reference graph's weighted IOR conversion preserves
whether IOR lies above or below one. The following coated cases pass:

| Case | Current RMSE | Current mean RGB error |
| --- | ---: | --- |
| Coat darkening 0 | 0.011237 | -0.000147, -0.000104, +0.000780 |
| Coat darkening 0.5 | 0.009129 | -0.000195, -0.000637, -0.000400 |
| Coat darkening 1 | 0.007020 | -0.000052, +0.000026, -0.000053 |
| Low roughness / non-default IOR | 0.007316 | +0.000072, +0.000197, +0.000805 |
| Inverted coat IOR ratio | 0.006099 | -0.000138, +0.000269, -0.000990 |
| High coat roughness | 0.005594 | -0.000263, -0.000622, +0.000162 |
| Specular weight 0.25 | 0.006432 | -0.000019, +0.000566, -0.000848 |
| Tinted dielectric specular | 0.006391 | -0.000033, +0.000386, +0.000633 |

Before compensation, the inverted-ratio and high-roughness cases had RMSE
0.012625 and 0.009748 and maximum absolute channel means 0.014903 and 0.010430;
both failed the channel-mean limit. White-furnace checks include the OpenPBR
path, and a Monte Carlo sampling estimate is checked against quadrature.

The `--strict-coat` diagnostic retains two metallic cases that fail the same
limits: metalness 0.5 gives RMSE 0.052400 and channel means
(-0.008397, -0.035459, -0.082817); metalness 1 gives RMSE 0.016186 and means
(-0.003102, -0.011813, -0.024309). They are not passing gate coverage. The
reference and implementation use different sphere meshes and rendering
methods, and other BSDF approximations may contribute.

This comparison covers a small controlled region, a uniform environment, and
selected materials, one procedural and one image texture. It does not establish full image, texture, roughness,
layering, transmission, OpenPBR, or OSL parity.
