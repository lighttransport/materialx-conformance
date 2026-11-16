# The GPU path tracer's reflection BSDF is not energy-conserving

Status: open; a fix is proposed in `patches/lightusd/0001-gpu-pt-energy-conserving-layering.patch`
(verified on the CPU only, NOT applied, needs a GPU run). Found 2026-11-16 by a CPU
build of the HIP/CUDA path-tracer kernel. Not sent upstream.

LightUSD `examples/lusdview/raytracer_kernel_src.txt` (`ptEvaluateReflection`, used for light
sampling, environment hits and BSDF-sampled bounces) sums its lobes without proper
layering:

- The diffuse lobe is weighted by `1 - F(v.h)` (the Fresnel at each half vector) instead of the
  specular layer's view throughput. At grazing view the specular lobe reflects a lot while the
  diffuse barely gives anything up.
- The sheen and coat lobes are added on top, and nothing below them is attenuated.

## Evidence

`tools/gpu/cpu_sweep.cc` compiles the kernel source unchanged as host C++ (`cpu_shim.h`; the
raw-string markers are stripped) and calls `ptEvaluateReflection` exactly as the path loop does
(same f0, diffuse, sheen and coat colours). It integrates `f cos` per channel over the hemisphere
(1,024 x 2,048 midpoint rule in mu = 1 - t^2 and phi, binary64 accumulation; only cases that
agree with the half-resolution run within 0.003 are counted). Six materials, roughness
0.02-1, four views:

| Material | Current | With the patch |
| --- | ---: | ---: |
| white dielectric | 1.2785 (roughness 0.3, mu 0.1) | 1.0004 |
| sheen over white dielectric | 1.3142 (roughness 0.3, mu 0.1) | 1.0042 |
| coat over white dielectric | 1.1822 (roughness 0.1, mu 0.4) | 1.0004 |
| coat over white metal | 1.1143 (roughness 0.1, mu 0.4) | 1.0003 |
| white metal (specular only) | 1.0003 | 1.0003 |
| black, IOR 2.4 | 0.4111 | 0.4111 |

Unconverged grazing cases go higher still (coat over white dielectric, mu 0.1: 1.8 and rising).

## Proposed fix

In `ptEvaluateReflection`:
- weight the diffuse lobe by `1 - F_schlick(n.v)`;
- attenuate the diffuse below the sheen by the sheen's directional albedo, `(0.5 + 0.5 r)/21` times the sheen colour;
- attenuate the whole base (diffuse, sheen and specular) by `1 - coatWeight F_coat(n.v)`.

Sampling is unchanged. The sampled throughput is `ptEvaluateReflection / mixture pdf`, so
evaluation and sampling stay consistent.

Not done: GPU validation. Re-run the lusdview GPU tests and the HIP/CUDA path-trace
references, since appearance changes for diffuse, sheen and coated materials, then apply.
The Vulkan path tracer (`vk/shaders/raytrace*.comp`) has its own BSDF and needs the same
audit. The transmission branch, which is inline in the path loop, is not covered by this sweep.

## Vulkan path tracer (2026-11-16)

`examples/lusdview/vk/shaders/raytrace.comp` `ptEvaluateReflection` is a direct GLSL twin of
the HIP function: the same lobes and the same `(1 - F(v.h))` diffuse weighting, with sheen and
coat added unattenuated. It therefore has the same energy violation. The same fix is proposed
in `patches/lightusd/0002-vk-pt-energy-conserving-layering.patch`. It applies cleanly, and the
patched shader compiles with `glslc --target-env=vulkan1.2`
(`-DLUSDVIEW_RT_PTEXTURE_IMAGE_CAP=256`). It is NOT applied. Applying it also needs
`build-shaders.sh`, to regenerate `embedded/raytrace_comp.spv.h`, and a GPU or llvmpipe test run.
