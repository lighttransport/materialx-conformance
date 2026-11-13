#!/usr/bin/env python3
"""Check conductor Airy response vectors using complex Fresnel amplitudes.

Uses MaterialX 1.39 genglsl spectral sensitivity, GGX and compensation formulas;
complex interface amplitudes independently determine reflectance and phase.
"""
import math, cmath

def sensitivity(opd, shift, i):
    phase=2*math.pi*opd
    val=[5.4856e-13,4.4201e-13,5.2481e-13][i]; pos=[1.6810e6,1.7953e6,2.2084e6][i]; var=[4.3278e9,9.3046e9,6.6121e9][i]
    f=val*math.sqrt(2*math.pi*var)*math.cos(pos*phase+shift)*math.exp(-var*phase*phase)
    if i==0: f+=9.7470e-14*math.sqrt(2*math.pi*4.5282e9)*math.cos(2.2399e6*phase+shift)*math.exp(-4.5282e9*phase*phase)
    return f/1.0685e-7

def airy(c, ns, ks, thickness, film):
    e=max(film,1); ct=math.sqrt(1-(1-c*c)/e**2)
    # Exact complex Fresnel amplitudes, using incident/transmitted admittances.
    r12s=((c-e*ct)/(c+e*ct))**2
    r12p=((e*c-ct)/(e*c+ct))**2
    phi1=[0 if c<math.cos(math.atan(e)) else math.pi, math.pi]
    xyz=[]
    for i,(n,k) in enumerate(zip(ns,ks)):
        z=complex(n,k); q=cmath.sqrt(z*z-e*e*(1-ct*ct));
        # Phase convention agrees with MaterialX's reflected amplitudes.
        rs=(e*ct-q)/(e*ct+q)
        rp=(z*z*ct-e*q)/(z*z*ct+e*q)
        R=[abs(rp)**2,abs(rs)**2]; ph=[cmath.phase(rp),cmath.phase(-rs)]
        r12=[r12p,r12s]; opd=2*e*ct*thickness*1e-9; S=0
        for j in range(2):
            t=1-r12[j]; dc=t*t*R[j]/(1-r12[j]*R[j]); S+=r12[j]+dc; cm=dc-t; r=math.sqrt(r12[j]*R[j]);
            for m in (1,2):
                cm*=r; S+=2*cm*sensitivity(m*opd,m*(ph[j]+phi1[j]),i)
        xyz.append(S/2)
    mat=[[2.3706743,-.9000405,-.4706338],[-.5138850,1.4253036,.0885814],[.0052982,-.0146949,1.0093968]]
    return [min(1,max(0,sum(a*b for a,b in zip(row,xyz)))) for row in mat]

def response(v,l,t,e):
    ndv=v[2];ndl=l[2]; h=[a+b for a,b in zip(v,l)]; hl=math.sqrt(sum(x*x for x in h));h=[x/hl for x in h];vh=sum(a*b for a,b in zip(v,h)); a=.3
    D=1/(math.pi*a*a*((h[0]/a)**2+(h[1]/a)**2+h[2]**2)**2)
    lv=math.sqrt(a*a+(1-a*a)*ndv*ndv);ll=math.sqrt(a*a+(1-a*a)*ndl*ndl);G=2*ndv*ndl/(ndv*ll+ndl*lv)
    x=ndv;y=a;x2=x*x;y2=y*y
    r0=.1003-.6303*x+9.748*y-2.038*x*y+29.34*x2-8.245*y2-26.44*x2*y+19.99*x*y2-5.448*x2*y2
    r1=.9345-2.323*x+2.229*y-3.748*x*y+1.424*x2-.7684*y2+1.436*x2*y+.2913*x*y2+.6286*x2*y2
    r2=1-1.765*x+8.263*y+11.53*x*y+28.96*x2-7.507*y2-36.11*x2*y+15.86*x*y2+33.37*x2*y2
    r3=1+.2281*x+15.94*y-55.83*x*y+13.08*x2+41.26*y2+54.9*x2*y+300.2*x*y2-285.1*x2*y2
    ess=min(1,max(0,r0/r2))+min(1,max(0,r1/r3))
    ns=[.183,.421,1.373];ks=[3.424,2.346,1.770]; f0=airy(1,ns,ks,t,e);f=airy(vh,ns,ks,t,e)
    return [D*G*fc*(1+(a0+(1-a0)/21)*(1-ess)/ess)/(4*ndv*ndl) for fc,a0 in zip(f,f0)]
if __name__ == '__main__':
    import re, sys
    from pathlib import Path
    expected=[response((0,0,1),(0,.6,.8),400,1.5),
              response((.8,0,.6),(0,.6,.8),400,1.5)]
    for path in sys.argv[1:]:
        data=Path(path).read_text().split('const v3 film_reference[]=',1)[1].split(';',1)[0]
        actual=[float(x) for x in re.findall(r'([0-9]*\.[0-9]+)f',data)]
        if len(actual)!=6 or any(abs(a-b)>1e-7 for a,b in zip(actual,sum(expected,[]))):
            raise SystemExit(f'{path}: thin-film response vectors do not match {expected}')
        print(f'{path}: independently computed conductor film vectors match')
