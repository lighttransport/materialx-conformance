# Metallic OpenPBR differed from MaterialXView

Status: resolved for the controlled no-thin-film reference cases. Mixing the
weighted generalized-Schlick metal closure with the dielectric base reduces
RMSE from 0.052400 to 0.005204 for metalness 0.5 and from 0.016186 to 0.004177
for metalness 1. Weighted, tinted, uncoated and other mixture cases also pass.
The CPU bridge now preserves above-one OpenPBR specular weights, reducing a
weight-1.5 case from RMSE 0.209898 to 0.004998. These comparisons are in the
normal reference gate; GPU shader limits, thin-film metal, transmission, and
broader OpenPBR parity remain open.

See [the comparison report](../../doc/validation/materialxview-2026-11-13.md)
for matching, thresholds and limitations.
