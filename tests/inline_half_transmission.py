#!/usr/bin/env python3
"""Independent actual normalized Snell transmission UV derivative checks."""
import argparse,struct,subprocess
from fractions import Fraction
from pathlib import Path
import mpmath as mp
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lake',required=True);p.add_argument('--lean-dir',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([a.lake,'env','lean','--run','Check/InlineHalfTransmission.lean'],cwd=a.lean_dir,text=True,stdout=subprocess.PIPE)
if r.returncode:raise RuntimeError(r.stdout)
mp.mp.dps=100
def val(b):
 q=Fraction(struct.unpack('<f',struct.pack('<I',b))[0]);return mp.mpf(q.numerator)/q.denominator
checks=boxes=0;cells=set();records=set()
for line in r.stdout.splitlines():
 if not line.startswith('T '):print(line,flush=True);continue
 z=list(map(int,line.split()[1:]));axis,k=z[:2];ax,ay,eta=map(val,z[2:5]);view=list(map(val,z[5:8]));bs=z[8:]
 length=mp.sqrt((ax*view[0])**2+(ay*view[1])**2+view[2]**2)
 s=[ax*view[0]/length,ay*view[1]/length,view[2]/length]
 def transmission(u,v):
  h=1-(1+s[2])*v;r=mp.sqrt(1-h*h)
  raw=[ax*(r*mp.cos(2*mp.pi*u)+s[0]),ay*(r*mp.sin(2*mp.pi*u)+s[1]),max(mp.mpf(0),h+s[2])]
  q=mp.sqrt(sum(x*x for x in raw));half=[x/q for x in raw]
  c=sum(x*y for x,y in zip(view,half));g=1-eta**2*(1-c*c)
  if g<=0:raise RuntimeError('regular test crossed TIR')
  raw=[(eta*c-mp.sqrt(g))*h-eta*v for h,v in zip(half,view)]
  q=mp.sqrt(sum(x*x for x in raw));return raw[k]/q
 for u in [mp.mpf(1)/8,mp.mpf(1)/8+mp.mpf(1)/512,mp.mpf(1)/8+mp.mpf(1)/256]:
  for v in [mp.mpf(4194304)/2**24,mp.mpf(4227071.5)/2**24,mp.mpf(4259839)/2**24]:
   f=(lambda t:transmission(t,v)) if axis==0 else (lambda t:transmission(u,t));x=u if axis==0 else v
   for order in range(3):
    y=f(x) if order==0 else mp.diff(f,x,order)
    if not val(bs[2*order])<=y<=val(bs[2*order+1]):raise RuntimeError(f'transmission derivative escaped: axis={axis}, k={k}, order={order}')
    checks+=1
 cell=tuple(z[2:8])
 record=(cell,axis,k)
 if record in records:raise RuntimeError('duplicate actual transmission record')
 records.add(record);cells.add(cell);boxes+=1
axes=[(0x3f800000,0x3f800000),(0x3e800000,0x3f400000)]
views=[(0,0,0x3f800000),(0x3f19999a,0,0x3f4ccccd),(0x3f7eb77f,0,0x3dcccccd)]
mandatory={(ax,ay,eta,*view) for ax,ay in axes for view in views for eta in (0x3f000000,0x3fc00000) if not(view[0]==0x3f7eb77f and eta==0x3fc00000 and ax==0x3e800000)}
if not mandatory<=cells or not 11<=len(cells)<=12 or boxes!=len(cells)*6 or checks!=boxes*27:raise RuntimeError('missing actual transmission coverage')
if records!={(cell,axis,k) for cell in cells for axis in (0,1) for k in range(3)}:raise RuntimeError('incomplete component/axis coverage')
print(f'PASS: 100-digit actual transmission cells={len(cells)}, boxes={boxes}, value/derivative comparisons={checks}')
