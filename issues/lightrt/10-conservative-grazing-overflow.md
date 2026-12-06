# Conservative glass response overflows at extreme grazing

Status: reproduced; patch prepared and tested in an overlay, not applied to LightRT.

Public bsdf_eval returns infinite RGB for an accepted conservative OpenPBR glass
material at view/light cosine 2^-149. Parameters: base weight/color one, specular
weight/color one, IOR 1.6, authored roughness 0.70710678, transmission one, no coat,
film or sheen. View and light are both (1,0,2^-149); native float normalization
retains these components. The public PDF remains finite.

The double specular calculation is finite, but its pointwise BRDF exceeds the
binary32 range and casts to infinity. A bounded hemispherical integral does not
imply a bounded pointwise BRDF. Thus the ideal energy proof cannot justify a
finite relative-error assumption for every native output.

The separate float ggx_G helper also returns NaN at these cosines because its
numerator and denominator underflow. The tested rough-transmission path returns
zero via its PDF guard before using that result. That helper observation alone
is not a public transmission failure.

Reproduce and test the proposed patch without modifying the native checkout:

```sh
python3 tests/albedo_grazing_patch.py \
  --source /path/to/lightrt/examples/mtlxrender \
  --patch patches/lightrt-conservative-finite-response.patch
```

The patch caps only explicitly conservative double specular responses at
FLT_MAX before conversion. A 300-case power-of-two grazing sweep fixes 13
conservative overflow cases; finite conservative and reference-mode results
remain bit-identical in that sweep. CTest: albedo_grazing_patch.

AlbedoFiniteSaturation proves that pre-rounding saturation lowers the response
and its integral, and that conversion of a nonnegative finite saturated rational
is finite with the ordinary relative-plus-underflow error bound. Native
intermediate evaluation and post-rounding integrated error are still separate.
The patch does not by itself prove full renderer energy conservation.
