"""KC gamma from EGS 2026 authors' source, inverse Hankel and SSA peak.

Synthetic fitted statistical surfaces, not a reconstruction of the photographs.
Lengths from the source use angular frequency. Requires NumPy and SciPy.
"""
from math import exp, expm1, gamma, pi, sqrt
from scipy.integrate import quad
from scipy.special import kv

# RMS height and correlation length in nanometres, gamma, source sample.
SAMPLES = [(808, 16664.6, 3.66, 'blasted stainless'),
           (280, 25694.9, 2.34, 'coarse brass'),
           (138, 19049.6, 2.11, 'medium brass'),
           (91, 35105.6, 2.04, 'fine brass'),
           (27, 198730., 1.949, 'mirror stainless')]


def characteristic(x, exponent):
    if x == 0:
        return 1.
    nu = (exponent-1)/2
    return min(1., 2**(1-nu)/gamma(nu)*x**nu*kv(nu,x))


def peak(g, exponent, cutoff):
    def integrand(t):
        c = characteristic(t, exponent)
        return t*exp(g*(c-1))*(-expm1(-g*c))
    value, error = quad(integrand, 0, cutoff, points=[.001,.01,.1,1,5,15],
                        epsabs=1e-11, epsrel=1e-10, limit=1000)
    if error > 1e-8:
        raise ArithmeticError((g, exponent, error))
    return value/(2*pi)


if __name__ == '__main__':
    print('surface,wavelength_nm,angle_deg,g,gamma,lc_angular_nm,ssa_peak,ghs_peak,ratio')
    for height, length, exponent, name in SAMPLES:
        for nm in (380, 550, 780):
            for cosine, degrees in ((1., 0), (.5, 60), (.08715574274765814, 85)):
                g = (4*pi*height*cosine/nm)**2
                value = peak(g, exponent, 48)
                other = peak(g, exponent, 64)
                assert abs(value-other) < 1e-9
                ssa = -expm1(-g)*(exponent-1)/(2*pi)
                print(name, nm, degrees, g, exponent, length, ssa, value, ssa/value, sep=',')
