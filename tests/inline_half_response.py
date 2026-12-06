#!/usr/bin/env python3
"""Independent derivatives of the actual coupled anisotropic joint response."""
import argparse,struct,subprocess
from fractions import Fraction
from pathlib import Path
import mpmath as mp
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lake',required=True);p.add_argument('--lean-dir',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([a.lake,'env','lean','--run','Check/InlineHalfResponse.lean'],cwd=a.lean_dir,text=True,stdout=subprocess.PIPE)
if r.returncode:raise RuntimeError(r.stdout)
mp.mp.dps=100
def val(b):
 q=Fraction(struct.unpack('<f',struct.pack('<I',b))[0]);return mp.mpf(q.numerator)/q.denominator
checks=boxes=0
for line in r.stdout.splitlines():
 if not line.startswith('R '):print(line,flush=True);continue
 z=list(map(int,line.split()[1:]));axis=z[0];view=list(map(val,z[1:4]));n,phase=z[4:6];bs=z[6:]
 if len(z)!=12:raise RuntimeError('invalid actual response record')
 ax=mp.mpf(1)/4;ay=mp.mpf(3)/4;eta=mp.mpf(1)/2
 length=mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2)
 s=[ax*view[0]/length,ay*view[1]/length,view[2]/length]
 rv=mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2)
 def mask(l):
  if l[2]<=0:return mp.mpf(0)
  rl=mp.sqrt((ax*l[0])**2+(ay*l[1])**2+l[2]**2)
  return l[2]*(view[2]+rv)/(view[2]*rl+l[2]*rv)
 def response(u,v):
  h=1-(1+s[2])*v;r=mp.sqrt(1-h*h)
  raw=[ax*(r*mp.cos(2*mp.pi*u)+s[0]),ay*(r*mp.sin(2*mp.pi*u)+s[1]),max(mp.mpf(0),h+s[2])]
  q=mp.sqrt(sum(x*x for x in raw));half=[x/q for x in raw]
  c=sum(x*y for x,y in zip(view,half));g=1-eta**2*(1-c*c);t=mp.sqrt(g)
  f=((eta*c-t)**2/(eta*c+t)**2+(c-eta*t)**2/(c+eta*t)**2)/2
  reflected=[2*c*h-v for h,v in zip(half,view)]
  raw=[(eta*c-t)*h-eta*v for h,v in zip(half,view)]
  q=mp.sqrt(sum(x*x for x in raw));trans=[raw[0]/q,raw[1]/q,-raw[2]/q]
  return f*mask(reflected)+(1-f)*mask(trans)
 u0=mp.mpf(phase)/8;u1=u0+mp.mpf(1)/n
 v0=mp.mpf(1)/4;v1=v0+mp.mpf(1)/n-mp.mpf(1)/2**24
 for u in [u0,(u0+u1)/2,u1]:
  for v in [v0,(v0+v1)/2,v1]:
   f=(lambda t:response(t,v)) if axis==0 else (lambda t:response(u,t));x=u if axis==0 else v
   for order in range(3):
    y=f(x) if order==0 else mp.diff(f,x,order)
    if not val(bs[2*order])<=y<=val(bs[2*order+1]):raise RuntimeError(f'actual response derivative escaped: view={view}, axis={axis}, order={order}')
    checks+=1
 boxes+=1
if (boxes,checks)!=(32,864):raise RuntimeError('missing actual response coverage')
print(f'PASS: 100-digit actual joint response boxes={boxes}, value/derivative comparisons={checks}')
