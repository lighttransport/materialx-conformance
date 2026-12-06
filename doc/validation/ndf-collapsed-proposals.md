# Collapsed finite NDF proposals

`MtlxSpec.NdfCollapsed` proves a universal collapse property of the strict
binary32 NDF cosine schedule:

```
sqrt((1-u)/(1+(alpha*alpha-1)*u))
```

If rounded `alpha*alpha-1` is exactly -1, every 24-bit radial grid index
produces the exact binary32 encoding of 1.0. Each 32-bit word maps to that
grid, so the result covers every word, including all low-byte variants and
the largest grid input. The proof uses exact representable complements,
finite rounded multiplication/division, and singleton square-root bounds;
it does not enumerate samples or assume unrounded arithmetic. A separate
corollary derives collapse when rounded alpha squared is zero.

At cosine one, the radius is exactly positive zero. For any finite azimuth
phase, the raw local vector is finite, has decoded x=y=0 and z=1, and has
squared norm exactly one. Signed zero bits in x/y may differ by azimuth; the
decoded direction is identical. Thus a continuous-density evaluator cannot
supply the proposal's measure at this atom.

`collapsedNdfAlpha` and native `mtlx_vf_ndf_alpha_collapsed` recognize finite
nonnegative alpha in [0,1] with rounded slope exactly -1. The slope test is
broader than testing alpha-square underflow alone. This is a sufficient
classifier; it does not characterize every possible quantization-induced
atom. Zero alpha is classified, although the existing positive-alpha native
NDF sampler continues to reject zero. Tests replay its zero-alpha arithmetic
limit explicitly and use the existing sampler on its positive-alpha domain.

`mtlxspec-ndf-collapsed` and `ndf_collapsed_native` compare exact classifier,
cosine and radius results with both native trees at O2 and under UBSan.
Independent rational checks compare exact alpha squared with
2^-25 + 2^-49, the two-rounding transition for this classifier, including
adjacent binary32 alpha values near that boundary. The tests also cover the
square-underflow tie at alpha=2^-75, local normalized direction values,
exception-flag preservation, and rejection under non-RNE or FTZ/DAZ.
The fixed zero-radius endpoint uses kernel `decide +kernel`, not
`native_decide`; the root axiom audit checks its dependencies.

This identifies a singular proposal and is a prerequisite for a correct
atomic R/T path. It does not yet supply branch masses, a paired BSDF, a
renderer rejection fallback, or a conservative-mode integration. Positive
parent rejections remain explicit. The full verification objective is open.

Verification result (2026-11-15): all 25 selected conformance gates passed
(315.56 s). The root audit checked 4,143 theorems (425 private) in 161 modules,
with only `Classical.choice`, `Quot.sound`, and `propext`. All 344 classifier
rows matched in both O2 and UBSan builds of both native copies; 263 classified
atoms passed exact rational transition checks. Both products built, public
headers compiled as C11/C++17, and the classifier symbol was verified in the
main archive. No default consumer changed in this milestone.
