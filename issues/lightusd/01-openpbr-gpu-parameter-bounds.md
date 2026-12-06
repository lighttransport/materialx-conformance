# GPU OpenPBR paths clamp soft specular controls

Status: source-level difference; GPU image impact has not been independently
measured. MaterialX OpenPBR 1.1.2 lists the specular-weight maximum and IOR
minimum as soft UI limits. The CPU MaterialX path now preserves nonnegative
specular weights above 1 and positive specular IORs below 1; controlled CPU
comparisons with MaterialXView pass for weight 1.5 and IOR 0.8.

The Vulkan raster and ray-tracing shaders still clamp specular weight to [0,1]
and enforce IOR >= 1 (for example `examples/lusdview/vk/shaders/mesh.frag`,
`raytrace.comp` and `raytrace_swbvh.comp`). Their graph-output paths also apply
these bounds. Investigate the remaining GPU backends and adjust their OpenPBR
model without changing USD Preview Surface semantics; verify on a permitted
headless GPU setup before claiming GPU parity.
