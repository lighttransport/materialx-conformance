# OSL testrender background table produces non-finite HDR pixels

Status: open reference-renderer limitation, observed at OSL
`9daade09ea55c08aa0e0437f03a275dc3af52219`.

The finite MaterialX `table_mountain.hdr` environment (peak 81408) rendered at
128² with a 2048² background importance table produces non-finite reference
pixels. Instrumenting the temporary testrender source counted 737 zero-PDF
entries followed by division, and the resulting EXR had 335 non-finite pixels.
`--background-resolution 2048 --environment <HDR> --exr-reader <reader>` in
`scripts/osl_image_compare.py` reproduces the non-finite rejection. At 512²,
this particular environment produced no zero-PDF entries and the tested EXRs
were finite. Lowering the table resolution changes the approximation and does
not guarantee safety for other environments.

See [OSL validation](../../doc/validation/osl-validation.md).

## Patched 2026-11-16

`patches/osl/0001` accumulates the background CDFs in double precision and gives texels
whose pdf still rounds to zero a zero weight. The CUDA table only gets the guard, and that
path is untested here. At `--background-resolution 2048` with `table_mountain.hdr`, all
four transmission probes are now finite (previously 335 non-finite pixels). The remaining
large linear RMSEs (up to 0.82) come from sun fireflies in both renderers: maxima of 53 to
168, against a 99.9th percentile of about 0.5. These are not invalid values.
