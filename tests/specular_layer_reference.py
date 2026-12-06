#!/usr/bin/env python3
"""Recalculate MaterialX GGX layer throughput and thin-film compensation.

The dielectric film uses complex Fresnel amplitudes. The generalized-Schlick
film follows the reference's second-interface and phase approximation.
"""
import sys,math
from conductor_reference import albedo,Q
from conductor_film_reference import airy,sensitivity

def terms(x,y):
    ess=float(albedo(Q(x),Q(y)))
    # Evaluating F0=0 with the r1/r3 coefficients independently.
    r1=.9345-2.323*x+2.229*y-3.748*x*y+1.424*x*x-.7684*y*y+1.436*x*x*y+.2913*x*y*y+.6286*x*x*y*y
    r3=1+.2281*x+15.94*y-55.83*x*y+13.08*x*x+41.26*y*y+54.9*x*x*y+300.2*x*y*y-285.1*x*x*y*y
    b=max(0,min(1,r1/r3));return ess-b,b

def schlick_film(c0,thickness,e):
    pi=math.pi; e=max(1,e);r12=((e-1)/(e+1))**2;t=1-r12;opd=2*e*thickness*1e-9;xyz=[]
    for j,f in enumerate(c0):
        root=math.sqrt(min(.99,max(.01,f))); eta=(1+root)/(1-root);r23=f/2; dc=t*t*r23/(1-r12*r23);cm=dc-t;amp=math.sqrt(r12*r23);phi=math.pi+(math.pi if eta<e else 0);value=r12+dc
        for m in (1,2):
            cm*=amp;value+=2*cm*sensitivity(m*opd,m*phi,j)
        xyz.append(value)
    mat=[[2.3706743,-.9000405,-.4706338],[-.5138850,1.4253036,.0885814],[.0052982,-.0146949,1.0093968]]
    return [min(1,max(0,sum(a*b for a,b in zip(row,xyz)))) for row in mat]
def throughput(view,kind,film):
    alpha=math.sqrt(.2*.7);A,B=terms(view,alpha);ess=A+B
    if kind=='d':
        f=((1.6-1)/(1.6+1))**2;c0=[f]*3;c90=[1]*3
        f0=airy(1,[1.6]*3,[0]*3,450,1.3) if film else c0
    else:
        c0=[.1,.35,.7];c90=[.9,.8,.6];f0=schlick_film(c0,500,1.4) if film else c0
    f90=[1]*3 if film or kind=='d' else c90
    return 1-.7*sum((A*a+B*b)*(1+(f+(g-f)/21)*(1-ess)/ess) for a,b,f,g in zip(c0,c90,f0,f90))/3
if __name__ == '__main__':
    import re
    from pathlib import Path
    values = [throughput(v,kind,film) for kind,film in
              [('d',False),('d',True),('s',False),('s',True)] for v in (1,.6)]
    for path in sys.argv[1:]:
        text=Path(path).read_text().split('layer_specular_reference[4][2] =',1)[1].split(';',1)[0]
        found=[float(x) for x in re.findall(r'([0-9]*\.[0-9]+)f',text)]
        if len(found)!=len(values) or any(abs(a-b)>2e-8 for a,b in zip(found,values)):
            raise SystemExit(f'{path}: layer throughput vectors differ from {values}')
        print(f'{path}: {len(values)} independent specular layer vectors match')
