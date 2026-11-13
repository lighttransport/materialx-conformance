# Standard Surface and OpenPBR specular layer differed from MaterialXView

Status: resolved for the controlled uncoated comparisons; broader layering
parity remains open. The single view-directional substrate attenuation and
corrected coat-darkening model reduce the Standard Surface and OpenPBR RMSEs
from 0.036158 and 0.036413 to 0.003451 and 0.003051 respectively. Both now
pass the unmodified reference thresholds. A connected coat-darkening input is
covered by the native graph evaluator, the LightUSD bridge, an analytic formula
check, and a rendered regression; white-furnace energy bounds still pass.

Coated OpenPBR cases remain different and have their own strict diagnostic.
See [the comparison report](../../doc/validation/materialxview-2026-11-13.md)
for conditions, measurements, and limitations.
