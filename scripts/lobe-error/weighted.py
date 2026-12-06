import os
HERE = os.path.dirname(os.path.abspath(__file__))
import math
from fractions import Fraction as Fr
exec(open(os.path.join(HERE,'chain.py')).read().split("def lobeT")[0])
exec(open(os.path.join(HERE,'badset.py')).read().split("def integrate")[0])
u_f=float(u)
def rho_dir(eta,a2,nv,nl,oh,ih,Bm=(1.5,0.5)):
    # transmission-lobe proved-style relative error at one direction (floats, same formulas as chain.py)
    B,m=Fr(3,2),Fr(499,1000)
    eh,eH2,E=hE(B,m)
    ohF=Fr(oh).limit_denominator(10**9); nlF=Fr(nl).limit_denominator(10**9); nvF=Fr(nv).limit_denominator(10**9); ihF=Fr(abs(ih)).limit_denominator(10**9)
    d0=dotErr(0); env=d0/nvF; enl=d0/nlF
    eoh=dotErr(eh)/ohF; eih=dotErr(eh)/ihF
    eG=epsG(max(env,enl))
    eT,_=fres(Fr(2,3),ohF,Fr(5,9),Fr(7,10),Fr(5,9),eoh)
    eD=epsD(E,a2)
    eMask=((1+eG)*(1+u)-1); eF2=(1+eMask)*(1+eT)*(1+u)-1
    eD1=(1+eD)*(1+u)-1; eD2=(1+eD1)*(1+eoh)*(1+u)-1
    eDens=((1+eD2)*(1+u)+env-1)/(1-env); eF3=(1+eF2)*(1+eDens)*(1+u)-1
    eDen=(1+u)*(1+eH2)*(1+u)-1; eJac=((1+eih)*(1+u)+eDen-1)/(1-eDen)
    eF4=(1+eF3)*(1+eJac)*(1+u)-1
    return float(((1+eF4)*(1+u)+enl-1)/(1-enl))
def weighted(eta,a,mu,N=140,M=60):
    a2=Fr(a).limit_denominator(1000)**2
    wo=(math.sqrt(1-mu*mu),0.0,mu)
    tot=0.0; err=0.0; worst=0.0
    for i in range(N):
        ml=(i+.5)/N; sl=math.sqrt(1-ml*ml)
        for j in range(M):
            ph=2*math.pi*(j+.5)/M
            wi=(sl*math.cos(ph),sl*math.sin(ph),-ml)
            hx=wo[0]+wi[0]/eta; hy=wi[1]/eta; hz=wo[2]+wi[2]/eta
            h2=hx*hx+hy*hy+hz*hz; hl=math.sqrt(h2); hx,hy,hz=hx/hl,hy/hl,hz/hl
            if hz<0: hx,hy,hz=-hx,-hy,-hz
            nv=wo[2]; nl=ml; nh=hz
            oh=wo[0]*hx+wo[2]*hz; ih=wi[0]*hx+wi[1]*hy+wi[2]*hz
            if not (nh>0 and oh>0 and ih<0): continue
            F=fd(oh,eta)
            if F>=1: continue
            root=math.sqrt(a*a+(1-a*a)*nv*nv); g1=2*nv/(nv+root)
            dens=Dg(nh,a)*g1*oh/nv; jac=-ih/(eta*eta*h2)
            f=Gg(nv,nl,a)/g1*(1-F)*dens*jac/nl
            w=f*nl*(1.0/N)*(2*math.pi/M)
            r=rho_dir(eta,a2,nv,nl,oh,ih)
            tot+=w; err+=r*w; worst=max(worst,r)
    return tot,err/tot,worst
for a,mu in ((0.7072,0.5),(1.0,0.5),(1.0,0.9)):
    T,rbar,worst=weighted(2/3,a,mu)
    print("alpha=%.3f mu=%.1f  T=%.4f   weighted rho_bar=%.3e   worst direction rho=%.3e"%(a,mu,T,rbar,worst))
