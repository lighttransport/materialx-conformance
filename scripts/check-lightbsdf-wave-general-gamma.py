"""Check general-gamma KC convolution by independent vector sampling."""
import numpy as np,runpy
from pathlib import Path
from scipy.integrate import quad
from scipy.special import j0
from math import pi,exp,expm1
f=runpy.run_path(str(Path(__file__).with_name('compare-lightbsdf-wave-measured-fits.py')))['characteristic']
rng=np.random.default_rng(11); n=300000
for gamma in (1.949, 3.66):
 for g in (1.,10.):
  orders=rng.poisson(g,n); pos=np.zeros((n,2))
  for j in range(orders.max()):
   ids=np.flatnonzero(orders>j); u=rng.random(len(ids)); theta=2*pi*rng.random(len(ids)); r=np.sqrt(np.expm1(-2/(gamma-1)*np.log1p(-u)))
   pos[ids,0]+=r*np.cos(theta);pos[ids,1]+=r*np.sin(theta)
  r=np.hypot(pos[:,0],pos[:,1]);r[orders==0]=np.inf
  def density(r):
   def integrand(t):
    p=f(t,gamma); return t*j0(r*t)*exp(g*(p-1))*(-expm1(-g*p))
   return quad(integrand,0,48,epsabs=1e-10,limit=1000)[0]/(2*pi)
  for lo,hi in ((0,1),(1,3),(3,10)):
   p=quad(lambda r:2*pi*r*density(r),lo,hi,epsabs=1e-7)[0]; obs=np.mean((r>=lo)&(r<hi)); se=np.sqrt(obs*(1-obs)/n)
   print(gamma,g,lo,hi,p,obs,se,flush=True); assert abs(obs-p)<5*se+1e-6
