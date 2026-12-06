#!/usr/bin/env python3
"""Actual material midpoint integral certificates versus independent quadrature."""
import argparse,struct,subprocess
from fractions import Fraction
from pathlib import Path
import mpmath as mp
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lake',required=True);p.add_argument('--lean-dir',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([a.lake,'env','lean','--run','Check/MaterialMidpointCell.lean'],cwd=a.lean_dir,text=True,stdout=subprocess.PIPE)
if r.returncode:raise RuntimeError(r.stdout)
mp.mp.dps=100
def val(b):
 q=Fraction(struct.unpack('<f',struct.pack('<I',b))[0]);return mp.mpf(q.numerator)/q.denominator
rules={n:mp.gauss_quadrature(n,'legendre') for n in (8,16)}
widths={};count=0;critical=0
for line in r.stdout.splitlines():
 if not line.startswith(('M ','C ')):print(line,flush=True);continue
 z=list(map(int,line.split()[1:]));iscritical=line.startswith('C ')
 if iscritical:
  ax,ay=map(val,z[:2]);eta=mp.mpf(3)/2;view=[mp.mpf(0),mp.mpf(0),mp.mpf(1)];n=4096
  lo=mp.mpf(z[3])/z[4];hi=mp.mpf(z[5])/z[6]
  oldlo=mp.mpf(z[7])/z[8];oldhi=mp.mpf(z[9])/z[10]
  if not oldlo<lo<=hi<oldhi:raise RuntimeError('critical integral failed strict narrowing')
 else:
  view=list(map(val,z[:3]));n=z[3]
  lo=mp.mpf(z[4])/z[5];hi=mp.mpf(z[6])/z[7]
  ax=mp.mpf(1)/4;ay=mp.mpf(3)/4;eta=mp.mpf(1)/2
 length=mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2)
 s=[ax*view[0]/length,ay*view[1]/length,view[2]/length];rv=length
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
 u0=mp.mpf(1)/8;u1=u0+mp.mpf(1)/n
 v0=mp.mpf(z[2])/2**24 if iscritical else mp.mpf(1)/4
 v1=v0+mp.mpf(1)/n-mp.mpf(1)/2**24
 def quadrature(order):
  nodes,weights=rules[order]
  return (u1-u0)*(v1-v0)/4*sum(weights[i]*weights[j]*response((u0+u1)/2+(u1-u0)*nodes[i]/2,(v0+v1)/2+(v1-v0)*nodes[j]/2) for i in range(order) for j in range(order))
 q8=quadrature(8);q16=quadrature(16)
 if abs(q8-q16)>mp.mpf('1e-30'):raise RuntimeError('quadrature did not converge')
 if not lo<=q16<=hi:raise RuntimeError('actual integral escaped certified midpoint bounds')
 if iscritical:
  critical+=1
  print(f'critical axes={float(ax)},{float(ay)} j0={z[2]} integral width ratio={float((hi-lo)/(oldhi-oldlo)):.9g}',flush=True)
 else:
  widths[tuple(z[:3]),n]=(hi-lo)/((u1-u0)*(v1-v0));count+=1
for view in {k[0] for k in widths}:
 if not widths[view,1024]<widths[view,256]:raise RuntimeError('actual material refinement failed to narrow normalized integral width')
 print(f'view_x_bits={view[0]} normalized widths: {float(widths[view,256]):.9g} -> {float(widths[view,1024]):.9g}',flush=True)
if count!=6 or critical!=4:raise RuntimeError('missing actual integral coverage')
print('PASS: 10 actual material midpoint integral enclosures, 4 strict near-critical narrowing checks, independent 100-digit 8/16-point tensor quadrature, 3 refinement checks')
