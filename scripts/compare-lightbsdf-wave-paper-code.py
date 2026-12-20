"""Compare KC3 full-plane transform with the paper code’s fitted eval.

Synthetic unit Fresnel, zero azimuth dependence, dimensionless radius.
See doc/design/lightbsdf-wave.md for source conventions and limitations.
"""
from math import exp, pi
from pathlib import Path
import runpy
from scipy.stats import poisson
oracle = Path(__file__).resolve().parents[2] / 'lightusd-assets/spectral/scripts/wave_ghs.py'
f=runpy.run_path(str(oracle))['continuous']
for g in (.01,.1,1,10,100,800):
 for r in (0.,1.,5.):
  kval=1000/550
  total=0.
  for m in range(1,128):
   if m < max(1,g-3*g**.5) or m > min(g+3*g**.5,128): continue
   T=m**(-.8); gamma=3*m**(.05)
   norm=1/(1-(1+kval*kval*T)**(-(gamma-1)/2))
   den=(1+T*r*r)**((gamma+1)/2)
   total+=poisson.pmf(m,g)*norm*(gamma-1)*T/(2*pi*den)
  ours=f(g,r)
  author=(1-exp(-g))*total
  print(g,r,ours,author,author/ours)
