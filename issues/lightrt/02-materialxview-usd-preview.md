# USD Preview Surface differed from MaterialXView under uniform light

Status: the controlled IOR-1 comparison passes at RMSE 0.002800 with maximum
channel mean 0.003076. The official IOR-1.5 default example also passes at RMSE
0.001655. Its comparison found and fixed a metalness-workflow bug: default-black
`specularColor` is ignored unless `useSpecularWorkflow` is enabled, preserving
dielectric Fresnel. Broader USD Preview parity remains open. See the
[2026-11-14 comparison report](../../doc/validation/materialxview-2026-11-14.md).
