# MaterialX OSL comparison

MaterialX `9176de82` generated OSL shaders, compiled with OpenShadingLanguage
`9daade09ea55c08aa0e0437f03a275dc3af52219` and rendered by its `testrender`.
The initial candidate was LightRT `86487c1` with its box filter; the OSL
reference used a tent filter. We used the existing LightRT verification
camera and analytic sphere framing, a constant linear white environment, 128²
images and 256 samples/pixel in each renderer. A central disk (radius 0.27 of
the image width) excludes the silhouette. The comparison fits one exposure
scalar in linear RGB and reports masked sRGB RMSE; this is a diagnostic, not
an absolute-radiance or full-image parity test.

| Material | Exposure fit | Masked sRGB RMSE |
| --- | ---: | ---: |
| OpenPBR default | 0.992109 | 0.007595 |
| OpenPBR car paint | 1.001865 | 0.012277 |
| OpenPBR pearl | 0.811626 | 0.030092 |
| Standard Surface glass | 0.900766 | 0.012159 |

The independent paths use different geometry representations and Monte Carlo
sampling; the exposure fit masks overall brightness differences. In particular,
the glass number does not establish general transmission parity.

## HDR environment and reference-renderer precision

With `table_mountain.hdr`, the original 2048² OSL background importance table
produced black pixels and OpenPBR default RMSE 0.210847. The input image has no
NaNs or infinities (maximum 81408). The raw reference EXR had 335 non-finite
pixels, all black in the PNG. An instrumented copy of OSL's `testrender` found
737 table entries with zero row/column PDF and 737 non-finite entries after
its division. This is evidence of a reference sampling precision failure for
this environment; the instrumented OSL source was restored after measurement.

At 512², that same instrumentation recorded zero zero-PDF entries. The
unmodified `testrender` produced these comparisons, and independently rerendered
float EXRs for all four cases contained no NaNs or infinities:

| Material | Exposure fit | Masked sRGB RMSE |
| --- | ---: | ---: |
| OpenPBR default | 0.993164 | 0.011521 |
| OpenPBR car paint | 0.996238 | 0.011373 |
| OpenPBR pearl | 0.917813 | 0.033208 |
| Standard Surface glass | 0.821355 | 0.028501 |

The 512² table changes the reference lighting approximation; it is not a
universal cure for arbitrary environments. The reference PNG clamps bright
values, while the linear EXRs reached as high as 148.125. These exposure-fitted,
8-bit comparisons therefore do not establish HDR radiance parity.

### Unclipped linear EXR comparisons

The optional EXR path rerenders the OSL scene to floating-point EXR, rejects
any non-finite channel anywhere in either image, and reports central-disk
linear RMSE and channel means after fitting one linear exposure. HDR results:

| Material | Fitted exposure | Linear RMSE | Mean RGB error |
| --- | ---: | ---: | --- |
| OpenPBR default | 0.985645 | 0.026288 | -0.000852, -0.000938, -0.001435 |
| OpenPBR car paint | 1.058495 | 0.792237 | -0.020922, -0.001570, +0.014870 |
| OpenPBR pearl | 0.762782 | 0.141093 | -0.058282, -0.079785, -0.021973 |
| Standard Surface glass | 0.479146 | 0.219629 | -0.065897, -0.071047, -0.071938 |

In uniform white, the respective linear RMSEs were 0.015113, 0.021264,
0.048302 and 0.048793. Exposure fitting still conceals absolute brightness
disagreement; the remaining differences can include geometry, environment
sampling, stochastic variance, reference closure differences and implementation
errors. The HDR car-paint and pearl discrepancies merit further isolation.

### Matched pixel filters and sample counts

OSL `testrender` uses a tent filter spanning two pixel widths; LightRT's
original default samples a one-pixel box. This difference is significant for
car paint's very sharp HDR highlight. LightRT `ae2acb3` adds a selectable tent
filter, and `e6427f0` fixes its standalone test build. At 16,384 samples per
pixel and otherwise identical settings, car paint's fitted linear RMSE versus
the unmodified OSL reference falls from 0.355253 (box) to 0.065473 (tent).
For a separate diagnostic only, changing the temporary OSL reference to a box
filter gave 0.039045; its source was restored. At 256 samples, the worst 1% of
pixels account for over 99.9% of the unfitted squared error. These observations
identify filter mismatch and highlight variance as material contributors; they
do not prove the remaining difference has a single cause.

With matching tent filters and 4,096 samples per pixel in both renderers, the
fitted linear EXR results are:

| Material | White RMSE | HDR RMSE | HDR fitted exposure | HDR mean RGB error |
| --- | ---: | ---: | ---: | --- |
| OpenPBR default | 0.005967 | 0.007907 | 0.987682 | +0.000158, -0.000045, -0.000660 |
| OpenPBR car paint | 0.009001 | 0.183458 | 0.644303 | -0.019017, -0.105685, -0.146416 |
| OpenPBR pearl | 0.045076 | 0.129656 | 0.804592 | -0.033155, -0.061420, -0.009724 |
| Standard Surface glass | 0.047909 | 0.238826 | 0.393907 | -0.077109, -0.085728, -0.088172 |

The comparison now defaults to matching tent filters; `--pixel-filter box`
reproduces the earlier setup, and `--spp` and `--osl-aa` independently control
the sample counts (`testrender` uses `osl-aa` squared samples). The old tables
above remain as historical measurements. EXR checks and exposure fitting have
the limitations already described.

### Thin-film reference limitation

The optional `--probe-pearl-film --exr-reader <reader>` renders four pearl
variants with subsurface and film individually toggled. At 256 samples and a
white environment, each pair of OSL EXRs was exactly identical when film
weight changed from zero to one, while the corresponding LightRT images had a
maximum linear difference of 0.316197. With subsurface disabled, the fitted
linear cross-renderer RMSE changed from 0.015741 without film to 0.042086 with
film. The BSDL MaterialX dielectric implementation in this OSL revision
registers film parameters but does not use them. This limits the OSL reference
for thin-film parity; it does not establish LightRT correctness. See the
[reference issue](../../issues/osl/01-testrender-materialx-thinfilm.md).

To enable these measurements, build the reader with an OpenEXR development
package and pass it to the comparison script:

```sh
c++ -std=c++17 scripts/read_exr_float.cc $(pkg-config --cflags --libs OpenEXR) -o /tmp/read_exr_float
# Add --exr-reader /tmp/read_exr_float to the script invocation.
```

Run `scripts/osl_image_compare.py --help` for the required executable and
library paths. It uses a temporary copy of the MaterialX utility shaders and
does not write to the MaterialX source checkout. Optional `--output-dir`
retains the render artifacts. This host's temporary OSL build used OpenImageIO
3.0.13, OpenColorIO 2.5.1, and LLVM 21; its MaterialX driver was built from
LightRT's `examples/mtlxrender/verify/mtlx_osl_render.cpp`. The script reports
measurements and intentionally does not declare an image pass/fail threshold.

### Specular-weighted transmission IOR

The `--probe-transmission-ior` option adds three controlled OpenPBR glass
materials (IOR 1.6, roughness 0.02, transmission weight 1, base weight 0,
specular weights 0, 0.25 and 1). On the table mountain HDR environment,
128 × 128 images with 1,024 samples per renderer, matching tent filters and a
512 × 512 OSL background table, the exposure-fitted central-mask linear RMSE
changed as follows after LightRT `75d0165`:

| Specular weight | Before | After |
| --- | ---: | ---: |
| 0 | 0.283993 | 0.044603 |
| 0.25 | 0.534446 | 0.490455 |
| 1 | 0.563841 | 0.563841 |

The zero-weight result is consistent with correcting the refraction direction;
the other results still show substantial discrepancies. These are diagnostic,
exposure-fitted comparisons, not a parity gate: renderer and geometry
implementation differences and other transmission approximations remain.

A subsequent LightRT change removed a duplicate OpenPBR glass reflection and
uses the reciprocal IOR for reflection on the interior side. For the
specular-weight 1 case above, the same reference and 1,024-sample settings gave
an exposure-fitted linear RMSE of 0.524666 after the change, versus 0.563841
before it; fitted exposure changed from 0.205830 to 0.792310. This remains a
large difference and is not a parity claim. A separate normal-incidence Monte
Carlo test found reflected energy approximately 0.040 both with and without
the transmission substrate, compared with approximately 0.080 with the old
duplicate-reflection path. A rough exiting interface beyond the critical angle
also retains near-total reflection. The glass branch remains an approximate
microfacet transmission model and does not yet establish general layering or
volume parity.

A rough-glass probe was added to `--probe-transmission-ior`: specular weight
1, IOR 1.6 and roughness 0.7. With the same HDR, 1,024-sample, 128 × 128 and
matching-filter settings, replacing the prior full-NDF glass proposal with
visible-normal GGX sampling and the correlated Smith masking weight changed
exposure-fitted linear RMSE from 0.234601 to 0.119565. Fitted exposures were
0.015823 and 1.463479 respectively. These diagnostic values do not establish
parity, and the large pre-change exposure difference indicates that outliers
strongly affected the fit. The correction applies to OpenPBR; other glass
paths retain their previous sampler.

The optional `--probe-coated-transmission` adds a rough, colored-coat glass
case with nonzero coat darkening. At the same 1,024-sample HDR settings, adding
the existing view-directional coat throughput, coat tint and graph-derived
darkening to the transmission branch changed fitted linear RMSE from 0.113921
to 0.084856 and fitted exposure from 0.376512 to 1.010925. This is a diagnostic
comparison; it does not demonstrate general coated-transmission parity. In
particular, fuzz attenuation and complete layered transport remain open.

### Fuzz over rough transmission

`--probe-fuzzed-transmission --exr-reader <reader>` adds four matched glass
materials: fuzz weight 0 or 0.8, each with coat weight 0 or 0.7. They use
specular IOR 1.6, specular roughness 0.7, transmission weight 1 and colored
fuzz. Under the uniform white environment at 128², matching tent filters and
1,024 samples per renderer, central-mask linear EXR comparisons gave:

| Coat | Fuzz | Fitted exposure | Fitted linear RMSE |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 1.487065 | 0.237144 |
| 0 | 0.8 | 1.513516 | 0.172384 |
| 0.7 | 0 | 1.637352 | 0.289754 |
| 0.7 | 0.8 | 1.599295 | 0.222395 |

The script also compares the unscaled, per-pixel linear change caused by the
fuzz toggle. For coat 0, the OSL and LightRT change RMS values are 0.063189 and
0.178843, with change RMSE 0.178742. For coat 0.7 they are 0.170137 and
0.047864, with change RMSE 0.164297. These estimates include independent
Monte Carlo noise and are not a proof of fuzz or transmission parity. At 256
samples, fitted RMSEs ranged from 0.183622 to 0.453147, demonstrating
substantial sampling sensitivity. The no-fuzz controls already show large
rough-transmission differences, so this comparison cannot isolate a fuzz
implementation error. This diagnostic intentionally has no pass threshold.

At 4,096 samples per renderer, the same four cases produced the following
fitted linear errors:

| Coat | Fuzz | Fitted exposure | Fitted linear RMSE |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 1.484155 | 0.225202 |
| 0 | 0.8 | 1.551933 | 0.107556 |
| 0.7 | 0 | 1.633157 | 0.191842 |
| 0.7 | 0.8 | 1.598767 | 0.182188 |

The unfitted fuzz-toggle change RMSE was 0.149603 without coat and 0.088162
with coat. Some estimates changed markedly from 1,024 samples, while the
uncoated, unfuzzed control remained near 0.23. LightRT's rough transmission
sampling is marked specular, and its environment next-event evaluation covers
reflection rather than transmission; this is a plausible contributor to
variance, not an established explanation of the remaining error. The OSL
path and geometry may also differ. `--skip-examples` runs only explicitly
selected probes, making convergence runs cheaper.

An isolated-interface Monte Carlo white-furnace sweep in LightRT `efb9944`
covers three view cosines, roughnesses 0.02/0.4/0.7 and both incident sides.
With 500,000 samples per case, estimates ranged from approximately 0.69 to
1.005 and met the numerical bound; the smooth cases remained near one.
Individual accepted samples on rough interior paths had weights far above
one, which is consistent with high variance but does not by itself identify
an error. The test does not model the complete sphere or prove parity with
OSL.

LightRT `fe231e6` changes the OpenPBR base-reflection proposal from full GGX
normal sampling to visible-normal sampling and updates its PDF. In a fixed
500,000-sample grazing interior furnace case (roughness 0.4, cosine 0.3),
the largest sampled throughput fell from 79.1685 to 11.8507; estimated energy
changed from 0.88421 to 0.88336. This does not bound all sample weights. The
new regression fails against the previous sampler. The full native suite and
all 26 golden checks pass.

At 1,024 samples the four OSL fitted linear RMSEs after this change were
0.304359, 0.134798, 0.286877 and 0.223133 (fuzz off/on, without/with coat).
These fluctuate in both directions compared with the previous 1,024-sample
results and do not demonstrate an image-parity improvement. The separate
rough-transmission proposal and missing transmission environment next-event
sampling remain unchanged.

LightRT `3fcc2c0` exposes a non-delta rough OpenPBR transmission response and
matching visible-normal refraction PDF to environment next-event estimation
and MIS. Samples with IOR effectively equal to one and smooth transmission
retain delta handling. Independent regression calculations reconstruct the
refraction half-vector Jacobian for both interface sides and compare the
sampled PDF and throughput against evaluation. At 1,024 samples the four
fuzzed-glass fitted linear RMSEs were 0.297910, 0.131678, 0.287004 and
0.223018 (fuzz off/on, without/with coat), close to the preceding run; this
does not establish a visible image-parity improvement. Other transmission
and layering approximations remain, and the result is not a general BSDF
correctness proof.
