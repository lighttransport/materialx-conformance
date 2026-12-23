# EXT-007 — a volume shader for smoke and fire, with spectra

[Design, semantics, proofs and measurements](../../doc/design/light-volume.md)

Two nodes, `light_volume` and `light_volume_spectral`, of type `volumeshader`. They cover what a
stock `volume` built from VDF and EDF nodes cannot say: coefficients per wavelength, soot that
absorbs what it emits at the brightness its temperature gives, and a medium whose spatial variation
is limited to three fields, so that a path tracer can bound it.

RGB renderers can use the fallback graph of `light_volume`, which is exact without fire.

Implemented in LightRT (`mtlxrender`, `spectral_pt`: CPU and CUDA) and LightUSD (`lusdrender`,
UsdVol, CPU and CUDA, RGB only). Local draft; nothing has been sent upstream.
