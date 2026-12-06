#!/usr/bin/env python3
"""Independent normalized-component values and unchanged derivative checks."""
import argparse,struct,subprocess
from fractions import Fraction
from pathlib import Path
import mpmath as mp
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lake',required=True);p.add_argument('--lean-dir',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([a.lake,'env','lean','--run','Check/PositiveNormalizedJet.lean'],cwd=a.lean_dir,text=True,stdout=subprocess.PIPE)
if r.returncode:raise RuntimeError(r.stdout)
mp.mp.dps=100
def val(b):
 q=Fraction(struct.unpack('<f',struct.pack('<I',b))[0]);return mp.mpf(q.numerator)/q.denominator
cases=checks=0
for line in r.stdout.splitlines():
 if not line.startswith('N '):print(line,flush=True);continue
 z=list(map(int,line.split()[1:]));xl,xh,yl,yh,zl,zh=map(val,z[1:7])
 bounds=[tuple(map(val,z[k:k+2])) for k in (7,9,11)]
 for x in [xl,(xl+xh)/2,xh]:
  for y in [yl,(yl+yh)/2,yh]:
   def f(t):return t/mp.sqrt(x*x+y*y+t*t)
   for k in range(5):
    t=zl+(zh-zl)*mp.mpf(k)/4
    for order,(l,u) in enumerate(bounds):
     value=f(t) if order==0 else mp.diff(f,t,order)
     if not l<=value<=u:raise RuntimeError(f'normalized derivative escaped: case={z[0]}, order={order}')
     checks+=1
 cases+=1
if (cases,checks)!=(5,675):raise RuntimeError('missing normalized value coverage')
print('PASS: 5 normalized-component boxes, 675 independent 100-digit value/derivative comparisons')
