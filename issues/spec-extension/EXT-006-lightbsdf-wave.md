# EXT-006 — experimental spectral diffraction

[Design, proof scope and validation](../../doc/design/lightbsdf-wave.md)

Opt-in CPU prototype for pure metal and the outer KSkin coat. Physical
parameters are illustrative. Keep disabled by default pending measured
surface validation. `wave_all_orders` adds a more accurate model for large phase
variance: mean error against the full transform falls from 0.311 to 0.024 of the
incident light for metals (F0 0.9) in the [sweep](../../doc/design/lightbsdf-wave.md#all-orders).
