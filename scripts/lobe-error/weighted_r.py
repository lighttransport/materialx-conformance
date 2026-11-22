import os
HERE = os.path.dirname(os.path.abspath(__file__))
import math
from fractions import Fraction as Fr
exec(open(os.path.join(HERE,'gen_ior.py')).read().split("IORS = {")[0])
exec(open(os.path.join(HERE,'badset.py')).read().split("def integrate")[0])
def rho_refl(eta,a2,nv,nl,vh,delta0,tmin,kappa,F0,S):
    m=Fr(min(max(2*vh,0.05),1.0)).limit_denominator(10**6)
    eh,eH2,E=hE(Fr(1),m)
    en=dotErr(eh)
    vhF=Fr(vh).limit_denominator(10**9); nvF=Fr(nv).limit_denominator(10**9); nlF=Fr(nl).limit_denominator(10**9)
    ec=en/vhF
    L=vhF+eta*tmin
    eF=sharpF0(eta,ec,L,delta0,kappa,S,F0)
    ed=errDR(u,en,a2)
    ev=dotErr(0)/nvF; el=dotErr(0)/nlF
    q=2*max(ev,el)+max(ev,el)**2; es=q; e1=(1+max(ev,el))*(1+es)-1; eD=e1; eN=(1+max(ev,el))**2-1
    eG=((1+eN)+eD-1)/(1-eD)
    b=(1+ed)**2-1
    if b>=1: return 1e9
    eDi=b/(1-b)
    eFD=(1+eF)*(1+eDi)-1; eFDG=(1+eFD)*(1+eG)-1
    eVL=(1+ev)*(1+el)-1
    if eVL>=1: return 1e9
    return float(((1+eFDG)+eVL-1)/(1-eVL))
def refl_weighted(eta,a,mu,N=120,M=48):
    a2=Fr(a).limit_denominator(1000)**2
    delta0=1-eta*eta; tmin=Fr(7,10); kappa=1-eta*eta; F0=((eta-1)/(eta+1))**2
    F0f=float(F0); S=Fr(3,2)
    while S*S*F0<2: S+=Fr(1,2)
    wo=(math.sqrt(1-mu*mu),0.0,mu)
    tot=0.0; err=0.0; m_bad=0.0
    for i in range(N):
        ml=(i+.5)/N; sl=math.sqrt(1-ml*ml)
        for j in range(M):
            ph=2*math.pi*(j+.5)/M
            wi=(sl*math.cos(ph),sl*math.sin(ph),ml)
            hx,hy,hz=wo[0]+wi[0],wo[1]+wi[1],wo[2]+wi[2]
            hl=math.sqrt(hx*hx+hy*hy+hz*hz); hx,hy,hz=hx/hl,hy/hl,hz/hl
            nv=wo[2]; nl=ml; nh=hz; vh=wo[0]*hx+wo[2]*hz
            if vh<=0: continue
            F=fd(vh,eta)
            f=F*Dg(nh,a)*Gg(nv,nl,a)/(4*nv*nl)
            w=f*nl*(1.0/N)*(2*math.pi/M)
            r=rho_refl(eta,a2,nv,nl,vh,delta0,tmin,kappa,F0,S)
            tot+=w
            if r<=1: err+=r*w
            else: m_bad+=w
    return tot,err/tot,m_bad/tot
for a,mu in ((0.7072,0.5),(1.0,0.5),(1.0,0.9)):
    Rr,rb,mb=refl_weighted(2/3,a,mu)
    T,_,_=(0,0,0)
    print("alpha=%.3f mu=%.1f  R=%.4f  weighted rho_bar_R=%.3e  mass with rho>1: %.2e"%(a,mu,Rr,rb,mb))
