#!/usr/bin/env python3
"""Independent constant-mask value/derivative checks of both joint schedules."""
import argparse,struct,subprocess
from fractions import Fraction
from pathlib import Path
import mpmath as mp
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--oracle',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([str(a.oracle)],text=True,stdout=subprocess.PIPE,check=True)
mp.mp.dps=100
def val(b):
 q=Fraction(struct.unpack('<f',struct.pack('<I',b))[0]);return mp.mpf(q.numerator)/q.denominator
mask=2/(mp.sqrt(1+mp.mpf(1)/64)+1)
rows=0;selections=0;critical=set();checks=0
for line in r.stdout.splitlines():
 if line.startswith('F '):
  z=list(map(int,line.split()[1:]));bs=z[1:]
  for order in range(3):
   y=mask if order==0 else mp.mpf(0)
   if not val(bs[2*order])<=y<=val(bs[2*order+1]):raise RuntimeError('constant-mask real response escaped a candidate enclosure')
  rows+=1
 elif line.startswith('C '):
  z=list(map(int,line.split()[1:]));axis,axb,ayb,j0=z[:4];bs=z[4:10];ref=z[10:12]
  # ref carries the previous selected critical certificate, before norm-jet correlation.
  ax=val(axb);ay=val(ayb);eta=mp.mpf(3)/2
  def mask(l):
   if l[2]<=0:return mp.mpf(0)
   rl=mp.sqrt((ax*l[0])**2+(ay*l[1])**2+l[2]**2)
   return 2*l[2]/(rl+l[2])
  def response(u,v):
   h=1-2*v;r=mp.sqrt(1-h*h)
   raw=[ax*r*mp.cos(2*mp.pi*u),ay*r*mp.sin(2*mp.pi*u),h+1]
   q=mp.sqrt(sum(x*x for x in raw));half=[x/q for x in raw];c=half[2]
   g=1-eta**2*(1-c*c)
   if g<=0:raise RuntimeError('near-critical regular test crossed TIR')
   t=mp.sqrt(g)
   f=((eta*c-t)**2/(eta*c+t)**2+(c-eta*t)**2/(c+eta*t)**2)/2
   reflected=[2*c*half[0],2*c*half[1],2*c*half[2]-1]
   raw=[(eta*c-t)*half[0],(eta*c-t)*half[1],(eta*c-t)*half[2]-eta]
   q=mp.sqrt(sum(x*x for x in raw));trans=[raw[0]/q,raw[1]/q,-raw[2]/q]
   return f*mask(reflected)+(1-f)*mask(trans)
  if max(abs(val(bs[4])),abs(val(bs[5])))>max(abs(val(ref[0])),abs(val(ref[1]))):raise RuntimeError('selected critical curvature exceeds the prior selected bound')
  for u in [mp.mpf(1)/8,mp.mpf(1)/8+mp.mpf(1)/8192,mp.mpf(1)/8+mp.mpf(1)/4096]:
   for v in [mp.mpf(j0)/2**24,(mp.mpf(j0)+mp.mpf('2047.5'))/2**24,mp.mpf(j0+4095)/2**24]:
    fn=(lambda t:response(t,v)) if axis==0 else (lambda t:response(u,t));x=u if axis==0 else v
    for order in range(3):
     y=fn(x) if order==0 else mp.diff(fn,x,order)
     if not val(bs[2*order])<=y<=val(bs[2*order+1]):raise RuntimeError(f'critical actual response derivative escaped: axis={axis}, order={order}')
     checks+=1
  critical.add((axb,ayb,j0))
 elif line.startswith('SELECT '):
  selections+=1;print(line,flush=True)
 else:print(line,flush=True)
if (rows,selections,len(critical),checks)!=(2,6,4,216):raise RuntimeError('missing candidate comparison coverage')
print('PASS: independent constant-mask values/zero derivatives and 216 actual near-critical value/derivative comparisons across 4 cells')
