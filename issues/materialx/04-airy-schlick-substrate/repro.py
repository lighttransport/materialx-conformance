#!/usr/bin/env python3
"""Transcription of the FRESNEL_MODEL_SCHLICK branch of MaterialX
mx_fresnel_airy (pbrlib/genglsl/lib/mx_microfacet_specular.glsl, 9176de82) at
the m = 0 (DC) term, for a film whose IOR equals the outside medium.

With eta2 = 1 the film interface vanishes (R12 = 0, T121 = 1, r123 = 0), so the
sum reduces to the substrate reflectance. A film identical to the outside
medium must leave the substrate Fresnel f unchanged.
"""
def airy_schlick_dc(f, R12=(0.0, 0.0), T121=(1.0, 1.0)):
    R23p = R23s = 0.5 * f                      # reference: per-polarization 0.5 * f
    I = 0.0
    Rs = T121[0] ** 2 * R23p / (1.0 - R12[0] * R23p)
    I += R12[0] + Rs                            # higher orders vanish: r123 = sqrt(R12*R23) = 0
    Rp = T121[1] ** 2 * R23s / (1.0 - R12[1] * R23s)
    I += R12[1] + Rp
    return 0.5 * I                              # reference: "Average parallel and perpendicular"


for f in (1.0, 0.9, 0.5):
    print(f"substrate f = {f:.2f}: airy (film ior 1) = {airy_schlick_dc(f):.4f}  expected {f:.4f}")
