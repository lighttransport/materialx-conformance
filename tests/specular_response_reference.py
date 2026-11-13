#!/usr/bin/env python3
"""Independently check MaterialX dielectric and Hoffman-Schlick GGX responses.

Uses complex interface amplitudes for dielectric films and separately evaluates
MaterialX's Schlick-film approximation, directional albedo and compensation.
"""
import math,sys
from conductor_film_reference import airy,sensitivity
from specular_layer_reference import terms

def hoff(c,c0,c82,c90,exponent):
 p=(1-c)**exponent;r=(6/7)**exponent;k=1/((1/7)*(6/7)**6)
 return [a+(d-a)*p-(a+(d-a)*r)*(1-b)*k*c*(1-c)**6 for a,b,d in zip(c0,c82,c90)]

def schlick_airy(c,c0,c82,c90,exp,thickness,e):
 e=max(e,1);ct=math.sqrt(1-(1-c*c)/(e*e));r12s=((c-e*ct)/(c+e*ct))**2;r12p=((e*c-ct)/(e*c+ct))**2
 phi1=[0 if c<math.cos(math.atan(e)) else math.pi,math.pi];fs=hoff(ct,c0,c82,c90,exp);opd=2*e*ct*thickness*1e-9;xyz=[]
 for j,f in enumerate(fs):
  root=math.sqrt(min(.99,max(.01,c0[j])));eta=(1+root)/(1-root);r23=.5*f;phi23=math.pi if eta<e else 0;out=0
  for r12,phi in zip((r12p,r12s),phi1):
   t=1-r12;dc=t*t*r23/(1-r12*r23);cm=dc-t;amp=math.sqrt(max(0,r12*r23));out+=r12+dc
   for m in (1,2):
    cm*=amp;out+=2*cm*sensitivity(m*opd,m*(phi+phi23),j)
  xyz.append(out*.5)
 mat=[[2.3706743,-.9000405,-.4706338],[-.5138850,1.4253036,.0885814],[.0052982,-.0146949,1.0093968]]
 return [min(1,max(0,sum(a*b for a,b in zip(row,xyz)))) for row in mat]

def response(v,l,kind,film):
 h=[a+b for a,b in zip(v,l)];hl=math.sqrt(sum(a*a for a in h));h=[a/hl for a in h];nv=v[2];nl=l[2];vh=sum(a*b for a,b in zip(v,h));ax=.2;ay=.7;alpha=math.sqrt(ax*ay)
 D=1/(math.pi*ax*ay*((h[0]/ax)**2+(h[1]/ay)**2+h[2]**2)**2);g=2*nv*nl/(nv*math.sqrt(alpha*alpha+(1-alpha*alpha)*nl*nl)+nl*math.sqrt(alpha*alpha+(1-alpha*alpha)*nv*nv))
 a,b=terms(nv,alpha);ess=a+b;c0=[.1,.35,.7];c82=[.7,.9,.3];c90=[.9,.8,.6]
 if kind=='d':
  n=1.6
  def bare(c):
   st=(1-c*c)/(n*n)
   if st>=1:return 1
   ct=math.sqrt(1-st);rs=(c-n*ct)/(c+n*ct);rp=(n*c-ct)/(n*c+ct);return (rs*rs+rp*rp)/2
  f0=airy(1,[n]*3,[0]*3,450,1.3) if film else [bare(1)]*3
  f=airy(vh,[n]*3,[0]*3,450,1.3) if film else [bare(vh)]*3
  f90=[1]*3;tint=[.5,.8,1]
 else:
  f0=schlick_airy(1,c0,c82,c90,4,500,1.4) if film else hoff(1,c0,c82,c90,4)
  f=schlick_airy(vh,c0,c82,c90,4,500,1.4) if film else hoff(vh,c0,c82,c90,4)
  f90=[1]*3 if film else c90;tint=[1]*3
 return [D*g*z*(1+(x+(y-x)/21)*(1-ess)/ess)*t/(4*nv*nl) for x,y,z,t in zip(f0,f90,f,tint)]
if __name__ == '__main__':
 import re
 from pathlib import Path
 cases=[('d',False),('d',True),('s',False),('s',True)]
 expected=[value for kind,film in cases for view in ((0,0,1),(.8,0,.6))
           for value in response(view,(0,.6,.8),kind,film)]
 for path in sys.argv[1:]:
  body=Path(path).read_text().split('specular_response_reference[4][2][3] =',1)[1].split(';',1)[0]
  found=[float(x) for x in re.findall(r'([0-9]*\.[0-9]+)f',body)]
  if len(found)!=len(expected) or any(abs(a-b)>2e-9 for a,b in zip(found,expected)):
   raise SystemExit(f'{path}: specular response vectors differ from {expected}')
  print(f'{path}: {len(expected)} independent specular response values match')
