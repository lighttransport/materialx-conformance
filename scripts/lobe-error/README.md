# Binary32 lobe-error numerics

Python (exact `Fraction`) evaluation of the same formulas as the Lean modules `LobeError*.lean`.

* `chain.py`: shared definitions (`dotErr`, `hE`, `epsG`, `epsD`, `fres`, ...). Each function mirrors one Lean `def`.
* `gen_ior.py` then `emit_ior.py`: compute the per-IOR bounds (eta = 3/2, 5/8, 8/5; both lobes) rounded up to three
  digits and write `verif/lean/MtlxSpec/LobeErrorIor.lean`. Run `python3 gen_ior.py && python3 emit_ior.py`.
* `badset.py`: quadrature of the transmission albedo split by direction class (what the hard cutoff leaves out).
* `weighted.py`, `weighted_r.py`: direction-dependent proved-style relative error `rho(x)`, averaged with the lobe
  weight (`rho_bar`), for the transmission and reflection lobes (entering side, eta = 2/3). These are numerical
  quadrature certificates; the Lean side proves the structure (`LobeErrorIntegral.lean`), not the integral value.

The Lean numeric lemmas must agree with these scripts; if they disagree, the script is the place to look first.
* `weighted_fast.py`: float version of `weighted.py` for fine grids and small alpha (the evaluation path, with the `D` term).
* `weighted_vndf.py`: the sampling path (visible-normal measure, no `D` term), reflection and transmission, `R`, `T`, `lambda`.
* `weighted_vndf_exit.py`: exiting side (eta = 3/2) with per-direction Fresnel margin and total internal reflection; `exit_table.txt` is its output. `PERDIR=1` uses the exact per-direction `F` as `Fm`.
* `domain_table.py` (`domain_table.txt`): sampling path, exact magnitudes, both IOR sides. `eval_table.py`, `eval_full.py` (`eval_table.txt`, `eval_full.txt`): evaluation path with the D term. `EXACT=1` selects per-direction exact Fresnel magnitudes.
* `eval_full.py` accepts `PERM=1` (per-direction |hraw| for the half-vector error) and `PERD=1` (per-direction d for the D term); outputs `eval_full_perm.txt`, `eval_full_perm_perd.txt`.
* `ABS=1` selects the absolute error (what the energy budget consumes) in `domain_table.py` and `eval_full.py`; `eval_full_abs.txt` is the evaluation path for both IOR pairs.
* `gen_surrogates.py`: emits `tests/generated/cert_surrogate_table.h` — 18 binary32 Chebyshev pieces (Lambda~, GGX radial, Fresnel per IOR band, Delta-band spline) with a C Clenshaw evaluator — plus `doc/validation/cert_surrogate_manifest.json` (per-piece measured errors and header SHA-256). The generator self-checks the quantized coefficients against a 60-digit reference at <= 2^-12 full-scale error (worst 1.67e-4). `--check` verifies both files are reproducible; registered as ctest `surrogate_table`.
The generator also emits GPU device headers (`tests/generated/cert_surrogate_table.glsl`
and `.cuh`, hashed in the manifest); `scripts/check-gpu-kernel.sh` compiles them offline
with glslc (vulkan1.2), nvcc (compute_80) and hipcc (gfx1201) — ctest `gpu_kernel_compile`.
* `check_cap_mass.py`: H4 pre-check for replacing `herr`. Splits the UV unit square at a sliver width rho, measures the sliver mass under the cap-input measure and the max error off it, and checks `max_err(G) + mass(G^c) <= 7e-4` at alpha=0.15, mu=1/16. The analytic route fits with slack (rho=1e-4 gives ~3.6e-5 for eta=3/2).
* `joint_envelope.py`: P1 check of the *joint* absolute-error envelope of the composed weights `W = F·G2/G1` in slope coordinates, the integrable Holder bound at the critical angle, and binary32 feasibility of the piecewise Lambda~/radial-density/Fresnel/Delta-band surrogates. See `doc/validation/joint-weight-envelope-2026-11-23.md`.
