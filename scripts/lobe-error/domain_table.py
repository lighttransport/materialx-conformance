"""Sampling-path domain table with exact per-direction magnitudes.
For each (alpha, mu): rho_sum = (rho_R R + rho_T T) / (R + T) and beta (bad-set visible-normal mass); the energy bound needs
rho_sum (1 + ...) + beta <= reserve.  No reflection-share or max() bound is used: R and T are the quadrature's own values."""
import os, sys, importlib.util
os.environ['EXACT'] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py")); mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); return mod
enter = load("weighted_vndf"); exitm = load("weighted_vndf_exit")
alphas = (0.09, 0.15, 0.3, 0.5, 0.707, 1.0); mus = (1 / 16, 1 / 8, 1 / 4, 1 / 2, 0.9)
def table(label, fn):
    print(label)
    print("alpha  " + "  ".join("mu=%.4f" % mu for mu in mus))
    for a in alphas:
        cells = []
        for mu in mus:
            val = fn(a, mu)
            cells.append("%.2e%s" % (val, "*" if val > 1.5e-3 else " "))
        print("%.3f  " % a + "  ".join(cells), flush=True)
def f_enter(a, mu):
    R, T, rR, rT, bad = enter.run(2 / 3, a, mu, N=260, M=90)
    return (rR * R + rT * T) / (R + T) + bad
def f_exit(a, mu):
    R, T, rR, rT, bad, sl, tir = exitm.run(1.5, a, mu, N=260, M=90)
    return (rR * R + rT * T) / (R + T) + bad
table("entering eta=2/3: rho_sum + beta   (* = above 1.5e-3)", f_enter)
table("exiting  eta=3/2: rho_sum + beta   (* = above 1.5e-3)", f_exit)
