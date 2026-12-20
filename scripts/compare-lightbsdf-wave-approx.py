"""Compare SSA to a peak-matched KC shape against the GHS transform.

The fitted width uses the oracle and is not an implementable runtime fit.
"""
from math import pi, expm1, sqrt
from pathlib import Path
from time import perf_counter
import runpy
from scipy.integrate import quad
oracle = Path(__file__).resolve().parents[2] / 'lightusd-assets/spectral/scripts/wave_ghs.py'
f = runpy.run_path(str(oracle))['continuous']
for g in [.01,.1,1,2,5,10,100,800]:
 mass=-expm1(-g); start=perf_counter(); width=sqrt(mass/(pi*f(g,0))); elapsed=perf_counter()-start
 def err(width):
  def a(r): return 2*pi*r*abs(mass/(pi*width**2*(1+(r/width)**2)**2)-f(g,r))
  return sum(quad(a,l,u,epsabs=2e-6,limit=200)[0] for l,u in [(0,1),(1,5),(5,20),(20,100)])
 print(g,width,err(1),err(width),elapsed,flush=True)
