# The Vulkan ray-query path tracer renders a colour-only DomeLight scene flat

Status: open, found 2026-11-17. Pre-existing: the shader before and after LightUSD
`15a0dc71e` gives identical output. Not sent upstream.

Scene: white-furnace sphere (`DomeLight` with `inputs:color = (1,1,1)`, intensity 1, no
texture; UsdPreviewSurface white diffuse, roughness 0.3; USD camera). Command:
`LUSDVIEW_RT_ALLOW_COLD_COMPILE=1 lusdview --headless --backend vk --vk-device radv --rt
--path-trace --pt-samples 64 --size 64x64 --linear-output out.exr --screenshot out.png`
on the RX 9070 XT (RADV), with "renderer: Vulkan (ray query)".

Result: the linear EXR is constant, 0.1200 on the sphere and 0.0153 in the background. A
uniform dome of radiance 1 must show 1.0 in the background, and about 1 on a white diffuse
sphere. The compute-BVH path tracer (the default with a cold pipeline cache), the HIP path
tracer and llvmpipe all render this scene correctly (background 1.0000, sphere ~1). So the
ray-query path tracer does not light from a texture-less (colour-only) DomeLight. It looks like
a constant ambient or preview shade instead of the path-traced dome. This also hides the
`issues/lightusd/04` BSDF fix in `raytrace.comp` from hardware validation.

Also note: with a cold ray-query pipeline cache, lusdview silently falls back to the compute-BVH
path tracer. Hardware tests of `raytrace.comp` therefore need `LUSDVIEW_RT_ALLOW_COLD_COMPILE=1`.
