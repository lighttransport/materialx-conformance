import numpy as np, runpy
from pathlib import Path
from scipy.integrate import quad
oracle = Path(__file__).resolve().parents[2] / 'lightusd-assets/spectral/scripts/wave_ghs.py'
f = runpy.run_path(str(oracle))['continuous']
rng=np.random.default_rng(77)
for g in (.1, 1, 10, 100, 800):
 n=300000
 order=rng.poisson(g,n)
 positions=np.zeros((n,2))
 for j in range(int(order.max())):
  idx=np.flatnonzero(order>j)
  u=rng.random(len(idx)); angle=2*np.pi*rng.random(len(idx)); r=np.sqrt(u/(1-u))
  positions[idx,0]+=r*np.cos(angle); positions[idx,1]+=r*np.sin(angle)
 radius=np.hypot(positions[:,0],positions[:,1]); radius[order==0]=np.inf
 for a,b in ((0,1),(1,3),(3,10),(10,30)):
  ref=quad(lambda r:2*np.pi*r*f(g,r),a,b,epsabs=2e-8,limit=500)[0]
  obs=np.mean((radius>=a)&(radius<b)); se=np.sqrt(obs*(1-obs)/n)
  score=abs(obs-ref)/(se+1e-15)
  print(g,a,b,ref,obs,se,score,flush=True)
  assert abs(obs-ref) <= 5*se + 2e-8
