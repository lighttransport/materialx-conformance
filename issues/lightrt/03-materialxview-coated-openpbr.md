# Coated OpenPBR reference comparisons

Status: the originally reported dielectric cases are resolved within the
controlled reference-image limits. Adding MaterialX dielectric Fresnel,
directional throughput and GGX energy compensation reduces the previously
failing inverted-IOR and high-roughness RMSE to 0.006099 and 0.005594; their
maximum absolute channel means are now 0.000990 and 0.000622. Weighted and
tinted dielectric cases also pass. These cases join the normal reference gate.

The coated metallic and mixed-metallic cases in the reference gate now pass
as well; see [the metallic finding](04-materialxview-metallic-openpbr.md) and
[the comparison report](../../doc/validation/materialxview-2026-11-13.md)
for the scene, metrics and limits. Positive-thickness film and broader layered
parity remain open.
