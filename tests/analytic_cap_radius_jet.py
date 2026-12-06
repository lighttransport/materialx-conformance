#!/usr/bin/env python3
"""Whole-cell analytic radius derivative checks and refinement convergence."""
import argparse,struct,subprocess
from fractions import Fraction
from pathlib import Path
import mpmath as mp
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lake',required=True);p.add_argument('--lean-dir',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([a.lake,'env','lean','--run','Check/AnalyticCapRadiusJet.lean'],cwd=a.lean_dir,text=True,stdout=subprocess.PIPE)
if r.returncode:raise RuntimeError(r.stdout)
mp.mp.dps=100
def val(b):
 q=Fraction(struct.unpack('<f',struct.pack('<I',b))[0]);return mp.mpf(q.numerator)/q.denominator
checks=cases=0;widths={}
for line in r.stdout.splitlines():
 if not line.startswith('K '):print(line,flush=True);continue
 z=list(map(int,line.split()[1:]));sl=mp.mpf(z[0])/z[1];sh=mp.mpf(z[2])/z[3]
 lo=mp.mpf(z[4])/2**24;hi=mp.mpf(z[5])/2**24;n=z[6]
 bounds=[tuple(map(val,z[k:k+2])) for k in (7,9,11)]
 for s in [sl,(sl+sh)/2,sh]:
  def radius(v):return mp.sqrt(1-(1-(1+s)*v)**2)
  for k in range(5):
   v=lo+(hi-lo)*mp.mpf(k)/4
   for order,(l,u) in enumerate(bounds):
    y=radius(v) if order==0 else mp.diff(radius,v,order)
    if not l<=y<=u:raise RuntimeError(f'analytic radius derivative escaped: n={n}, order={order}')
    checks+=1
 widths[tuple(z[:5]),n]=[u-l for l,u in bounds];cases+=1
for key in {k[0] for k in widths}:
 for order in range(3):
  if not widths[key,4096][order]<widths[key,256][order]<widths[key,16][order]:raise RuntimeError('radius derivative interval failed to narrow with cell refinement')
if (cases,checks)!=(27,1215):raise RuntimeError('missing analytic radius coverage')
print('PASS: 27 refined actual radius boxes, 1215 independent 100-digit value/derivative comparisons, 27 strict convergence checks')
