#!/usr/bin/env python3
"""Independent derivatives of existing prepared Fresnel and joint response expressions."""
import argparse, struct, subprocess
from pathlib import Path
from fractions import Fraction
import mpmath as mp
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lake',required=True);p.add_argument('--lean-dir',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([a.lake,'env','lean','--run','Check/JetExpressionCompiler.lean'],cwd=a.lean_dir,text=True,stdout=subprocess.PIPE)
if r.returncode: raise RuntimeError(r.stdout)
mp.mp.dps=100
def val(b):
 q=Fraction(struct.unpack('<f',struct.pack('<I',b))[0]);return mp.mpf(q.numerator)/q.denominator
def fresnel(eta,c):
 g=1-eta*eta*(1-c*c)
 if g<=0:return mp.mpf(1)
 t=mp.sqrt(g)
 return ((eta*c-t)**2/(eta*c+t)**2+(c-eta*t)**2/(c+eta*t)**2)/2
# Distinct outgoing masks retain Fresnel dependence in joint power.
mask_r=2/(mp.sqrt(1+mp.mpf(1)/64)+1)
mask_t=2/(mp.sqrt(1+mp.mpf(9)/256)+1)
count=0
for line in r.stdout.splitlines():
 if not line.startswith('J '):print(line);continue
 eta,op,*bs=map(int,line.split()[1:]);eta=val(eta)
 f=(lambda x:fresnel(eta,x)) if op==0 else (lambda x:fresnel(eta,x)*mask_r+(1-fresnel(eta,x))*mask_t)
 for k in range(9):
  x=mp.mpf(15)/32+mp.mpf(k)/128
  for order in range(3):
   y=f(x) if order==0 else mp.diff(f,x,order)
   if not val(bs[2*order])<=y<=val(bs[2*order+1]):raise RuntimeError(f'enclosure failure {eta} {op} {order}')
   count+=1
if count!=108:raise RuntimeError('missing coverage')
print(f'PASS: 100-digit prepared response value/derivative comparisons={count}')
