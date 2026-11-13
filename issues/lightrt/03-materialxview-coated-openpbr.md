# Coated OpenPBR still differs from MaterialXView

Status: reproduced. A uniform white environment and central sphere crop show
linear RMSE 0.022795, 0.017628, and 0.013218 with coat-darkening amounts 0,
0.5, and 1. Each exceeds at least one of the unchanged RMSE or channel-mean
limits. The prior implementation measured 0.122926, 0.193386, and 0.266968.
Run `scripts/materialx_view_compare.py --strict-coat` with the reference paths
under LightUSD's `scripts/xctest.sh`. See
[the comparison report](../../doc/validation/materialxview-2026-11-13.md)
for complete scene setup, channel errors, and comparison limitations.
