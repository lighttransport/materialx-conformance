#!/usr/bin/env python3
"""Recompute isotropic and anisotropic conductor vectors with 60-digit Decimal arithmetic.

Equations are transcribed independently from MaterialX 1.39 genglsl's
conductor Fresnel, GGX NDF/G2, directional-albedo and compensation.
"""
import re
import sys
from pathlib import Path
from decimal import Decimal as D, getcontext
getcontext().prec=60
Q=lambda x:D(str(x))
eta=list(map(Q,[.183,.421,1.373])); ext=list(map(Q,[3.424,2.346,1.770])); pi=Q('3.1415926535897932384626433832795028841971693993751')
def fres(c,n,k):
 c2=c*c;ss=1-c2;t0=n*n-k*k-ss;ab=(t0*t0+4*n*n*k*k).sqrt();aa=max((ab+t0)/2,D(0)).sqrt();u=ab+c2;v=2*aa*c;rs=(u-v)/(u+v);return rs*(1+(c2*ab+ss*ss-v*ss)/(c2*ab+ss*ss+v*ss))/2
def albedo(x,y):
 x2=x*x;y2=y*y
 def terms(c): return c[0]+c[1]*x+c[2]*y+c[3]*x*y+c[4]*x2+c[5]*y2+c[6]*x2*y+c[7]*x*y2+c[8]*x2*y2
 co=[[.1003,-.6303,9.748,-2.038,29.34,-8.245,-26.44,19.99,-5.448],[.9345,-2.323,2.229,-3.748,1.424,-.7684,1.436,.2913,.6286],[1,-1.765,8.263,11.53,28.96,-7.507,-36.11,15.86,33.37],[1,.2281,15.94,-55.83,13.08,41.26,54.9,300.2,-285.1]]
 r=[terms(list(map(Q,c))) for c in co];return sum(max(D(0),min(D(1),r[i]/r[i+2])) for i in (0,1))
def calc(alpha,v,l,h,vh):
 a,v,l,h,vh=map(Q,(alpha,v,l,h,vh));a2=a*a;den=a2*h*h+1-h*h;d=a2/(pi*den*den);g=2*v*l/(v*(a2+(1-a2)*l*l).sqrt()+l*(a2+(1-a2)*v*v).sqrt());e=albedo(v,a)
 return [d*g*fres(vh,n,k)*(1+(fres(D(1),n,k)+(1-fres(D(1),n,k))/21)*(1-e)/e)/(4*v*l) for n,k in zip(eta,ext)]
cases=[(.1,1,1,1,1),(.5,.6,.8,.94,.8),(1,.2,.4,.75,.55),(.025,.02,.05,.9,.7),(.001,1,1,1,1),(.7,.8,.8,.8,1)]
anisotropic_cases=[(.1,.6,.48,.64,.6),(.1,.6,.64,.48,.6),
                   (.6,.1,.48,.64,.6),(.025,.8,.6,0,.8)]

def calc_anisotropic(ax,ay,hx,hy,hz):
 ax,ay,hx,hy,hz=map(Q,(ax,ay,hx,hy,hz))
 avg=(ax*ay).sqrt()
 iso=avg*avg/(pi*(avg*avg*hz*hz+1-hz*hz)**2)
 denom=(hx/ax)**2+(hy/ay)**2+hz*hz
 anisotropic=1/(pi*ax*ay*denom*denom)
 return [value*anisotropic/iso for value in calc(avg,.6,.8,hz,.8)]

def read_cases(path, name="cases"):
 text=Path(path).read_text()
 body=text.split(f'static const Case {name}[] = {{',1)[1].split('\n};',1)[0]
 matches=re.findall(r'\{\{([^{}]+)\},\s*\{([^{}]+)\}\}',body)
 return [([Q(x.strip().removesuffix('f')) for x in left.split(',')],
          [Q(x.strip().removesuffix('f')) for x in right.split(',')])
         for left,right in matches]

def check(path):
 actual=read_cases(path)
 if len(actual)!=len(cases): raise SystemExit(f'{path}: unexpected vector count')
 for i,((ins,outputs),case) in enumerate(zip(actual,cases)):
  if ins != list(map(Q,case)): raise SystemExit(f'{path}: inputs differ for case {i}')
  for channel,(found,want) in enumerate(zip(outputs,calc(*case))):
   if abs(found-want)>Q('1e-8')*max(D(1),abs(want)):
    raise SystemExit(f'{path}: case {i} channel {channel} differs: {found} vs {want}')
 anisotropic=read_cases(path,"anisotropic_cases")
 if len(anisotropic)!=len(anisotropic_cases): raise SystemExit(f'{path}: unexpected anisotropic vector count')
 for i,((ins,outputs),case) in enumerate(zip(anisotropic,anisotropic_cases)):
  if ins != list(map(Q,case)): raise SystemExit(f'{path}: anisotropic inputs differ for case {i}')
  for channel,(found,want) in enumerate(zip(outputs,calc_anisotropic(*case))):
   if abs(found-want)>Q('1e-8')*max(Q('1e-4'),abs(want)):
    raise SystemExit(f'{path}: anisotropic case {i} channel {channel} differs: {found} vs {want}')
 print(f'{path}: {len(actual)} isotropic and {len(anisotropic)} anisotropic conductor vectors match')

if __name__=='__main__':
 if len(sys.argv)>1:
  for path in sys.argv[1:]: check(path)
 else:
  for case in cases:
   print(case, tuple(str(x) for x in calc(*case)))
