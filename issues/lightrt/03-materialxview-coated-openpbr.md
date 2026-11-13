# Coated OpenPBR reference comparisons

Status: resolved for the original three controlled comparisons; broader coat
parity remains open. Applying the OpenPBR graph's TIR-safe coat-relative IOR
and coat-dependent base roughness reduced RMSE for darkening 0, 0.5 and 1 from
0.022795/0.017628/0.013218 to 0.011253/0.009241/0.007219. Those three and a
low-roughness, non-default-IOR case now pass the unmodified reference limits.

The strict diagnostic still fails for inverted IOR ratio and high roughness:
maximum absolute channel-mean errors are 0.014903 and 0.010430 against a 0.01
limit. Run `scripts/materialx_view_compare.py --strict-coat` with the reference
paths under LightUSD's `scripts/xctest.sh`. See
[the comparison report](../../doc/validation/materialxview-2026-11-13.md)
for complete scene setup, RMSE, channel errors, and comparison limitations.
