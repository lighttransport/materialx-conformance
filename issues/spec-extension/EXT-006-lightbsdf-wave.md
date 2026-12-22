# EXT-006 — experimental spectral diffraction

[Design, proof scope and validation](../../doc/design/lightbsdf-wave.md)

Opt-in CPU prototype for pure metal and the outer KSkin coat. Physical
parameters are illustrative. Keep disabled by default pending measured
surface validation. `wave_all_orders` adds a more accurate model for large phase
variance: mean error against the full transform falls from 0.311 to 0.024 of the
incident light for metals (F0 0.9) in the [sweep](../../doc/design/lightbsdf-wave.md#all-orders).

Brushed surfaces have a second correlation length (`correlation_length_v_nm`, `wave_rotation`). Fitted,
it matches four measured brushed metals with an L1 error of 0.13 to 0.26, against 1.6 to 1.7 for one
length ([brushed surfaces](../../doc/design/lightbsdf-wave.md#brushed-surfaces)). The fit is not a prediction from their height maps.

Fitted at 550 nm and normal incidence, all orders predicts measured sandblasted aluminium at other
wavelengths better than GGX (L1 0.07 to 0.15 against 0.11 to 0.17) and at other incidences about as well;
light far from the mirror direction is too weak and not blue enough
([other wavelengths and angles](../../doc/design/lightbsdf-wave.md#other-wavelengths-and-angles)).

A second, finer height field (`fine_height_rms_nm`, `fine_correlation_length_nm`, metal only) raises that
light from 0.10-0.82 to 0.56-0.83 of the measured level on five of the six samples and leaves the other
errors about the same. It is a fit: the height maps do not resolve that scale
([two scales](../../doc/design/lightbsdf-wave.md#two-scales)).
