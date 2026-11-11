# Unified-noise exact fragment — 2026-11-12

The Lean noise evaluator now models the 2D and 3D `unifiednoise` nodegraphs when `jitter = 1`.
At this value the graph's `(jitter - 1) * 90000` degree rotation is the identity, keeping inputs
in the exact-rational domain. Modeled branches are Perlin, Cell, Worley Solid, and Fractal. The
output range remap and optional clamp are included. Worley Distance is not included because its
square-root result is not rational; non-default jitter also remains open.

Eight generated vectors exercise those four branches in both dimensions. The vectors use explicit
coordinates, frequency, offset, output range and clamp settings. LightRT runs them through its XML
reader and evaluator along with the existing suite: 1,136 exact and 102 approximate rows, zero
failures. The selected conformance CTest gates also pass: Lean build, runtime checks, vector drift,
LightUSD vector-copy consistency, LightRT vector-copy consistency, LightRT replay, and LightRT's
node-truth test (7/7).

LightUSD's Tydra constant evaluator currently filters out `unifiednoise2d` and `unifiednoise3d`; it
still replays 94 of the 102 approximate rows. The eight unified-noise rows are therefore not yet a
LightUSD parity claim. This increment does not start the Phase 3 validation renderer.
