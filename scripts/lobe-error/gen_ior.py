import os
HERE = os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction as Fr
import math, sys
exec(open(os.path.join(HERE,'chain.py')).read().split("def lobeT")[0])
def up(x, sig=3):
    """round a nonnegative Fraction up to `sig` significant digits, as an exact Fraction"""
    if x == 0: return Fr(0)
    e = 0
    y = Fr(x)
    while y >= 10**sig: y /= 10; e += 1
    while y < 10**(sig-1): y *= 10; e -= 1
    n = -((-y.numerator)//y.denominator)   # ceil
    return Fr(n) * (Fr(10)**e)
def lean(fr):
    fr = Fr(fr)
    return f"({fr.numerator} / {fr.denominator} : ℝ)" if fr.denominator != 1 else f"({fr.numerator} : ℝ)"
def leann(fr):  # no type ascription, for use inside already-real contexts
    fr = Fr(fr)
    return f"{fr.numerator} / {fr.denominator}" if fr.denominator != 1 else f"{fr.numerator}"
def errDR(u0,en,a2):
    A1=en*(2+en); B=u0*(1+en)**2+u0*(1+(1+en)**2*(1+u0))+A1
    return (B+(2*u0+u0*u0)*(1+B))/a2+A1
def sharpF0(eta,ec,L,delta0,kappa,S,Fmin):
    eC2=(1+ec)**2*(1+u)-1; Am=eC2+u*(1+eC2); As=eta*eta*(Am+u*(1+Am)*(2+u)); AD=As+u*(1+As)
    a=AD/delta0; et=a+u*(1+a); eEC=(1+ec)*(1+u)-1
    errNum=(eEC*eta+et)+u*((eta+1)+(eEC*eta+et)); eDen=Mx(eEC,et)+u*(1+Mx(eEC,et))
    eRs=((1+errNum/(kappa/(eta+1)))*(1+u)+eDen-1)/(1-eDen); eRs2=(1+eRs)**2*(1+u)-1
    eET=(1+et)*(1+u)-1; errPn=(ec+eET*eta)+u*((1+eta)+(ec+eET*eta)); ePd=Mx(ec,eET)+u*(1+Mx(ec,eET))
    kP=(errPn/L+ePd)/(1-ePd); A=kP+u*(1+kP)
    T=A*S+A*A/(2*Fmin); ey=T+u*(1+T)
    return eRs2+ey+u*(1+eRs2+ey)
def Fexact(c,eta):
    s2=eta*eta*(1-c*c)
    if s2>=1: return 1.0
    t=math.sqrt(1-s2); rs=(eta*c-t)/(eta*c+t); rp=(c-eta*t)/(c+eta*t); return .5*(rs*rs+rp*rp)

IORS = {
 "ex32": dict(eta=Fr(3,2), B=Fr(2,3), m=Fr(33,100), ohmin=Fr(9,10), delta0=Fr(1,2), tmin=Fr(7,10), kappa=Fr(5,4)),
 "en58": dict(eta=Fr(5,8), B=Fr(8,5), m=Fr(59,100), ohmin=Fr(1,2), delta0=Fr(39,64), tmin=Fr(3,4), kappa=Fr(39,64)),
 "ex85": dict(eta=Fr(8,5), B=Fr(5,8), m=Fr(37,100), ohmin=Fr(9,10), delta0=Fr(1,2), tmin=Fr(7,10), kappa=Fr(39,25)),
}
a2=Fr(1,2); nvmin=Fr(1,16); ihmin=Fr(1,2)
rows={}
for tag,P in IORS.items():
    eta,B,m=P['eta'],P['B'],P['m']
    eh,eH2,E=hE(B,m)
    d0=dotErr(0)
    env=d0/nvmin
    ehh=eh
    eoh=dotErr(ehh)/P['ohmin']; eih=dotErr(ehh)/ihmin
    eG=epsG(env)
    L=P['ohmin']+eta*P['tmin']
    # transmission Fresnel 1-F
    Tmin=4*eta*P['ohmin']*P['tmin']/(eta+1)**2
    eT,_=fres(eta,P['ohmin'],P['delta0'],P['tmin'],P['kappa'],eoh)
    eD=epsD(E,a2)
    eMask=((1+eG)*(1+u)-1); eF2=(1+eMask)*(1+eT)*(1+u)-1
    eD1=(1+eD)*(1+u)-1; eD2=(1+eD1)*(1+eoh)*(1+u)-1
    eDens=((1+eD2)*(1+u)+env-1)/(1-env); eF3=(1+eF2)*(1+eDens)*(1+u)-1
    eDen=(1+u)*(1+eH2)*(1+u)-1; eJac=((1+eih)*(1+u)+eDen-1)/(1-eDen)
    eF4=(1+eF3)*(1+eJac)*(1+u)-1
    tot=((1+eF4)*(1+u)+env-1)/(1-env)
    rows[tag]=dict(P=P,E=E,eh=eh,eH2=eH2,env=env,eoh=eoh,eih=eih,eG=eG,eT=eT,eD=eD,tot=tot,L=L,Tmin=Tmin,eoh_chk=eoh)
    print(tag, {k:float(v) for k,v in dict(E=E,eoh=eoh,eG=eG,eT=eT,eD=eD,tot=tot).items()})
import pickle
pickle.dump(rows,open(os.path.join(HERE,'rows.pkl'),'wb'))
