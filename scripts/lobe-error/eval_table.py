"""Evaluation-path (NEE/MIS, with the D term) transmission error with exact per-direction Fresnel magnitudes."""
import os, sys, importlib.util
os.environ['EXACT'] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("wf", os.path.join(HERE, "weighted_fast.py")); wf = importlib.util.module_from_spec(spec); spec.loader.exec_module(wf)
alphas = (0.09, 0.15, 0.3, 0.5, 0.707, 1.0); mus = (1 / 16, 1 / 8, 1 / 4, 1 / 2, 0.9)
print("evaluation path, transmission, entering eta=2/3: rho_bar + bad mass   (* = above 1.5e-3)")
print("alpha  " + "  ".join("mu=%.4f" % mu for mu in mus))
for a in alphas:
    cells = []
    for mu in mus:
        T, rb, bad = wf.weighted(2 / 3, a, mu, N=260, M=90)
        v = rb + bad; cells.append("%.2e%s" % (v, "*" if v > 1.5e-3 else " "))
    print("%.3f  " % a + "  ".join(cells), flush=True)
