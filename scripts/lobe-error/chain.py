from fractions import Fraction as Fr
u=Fr(1,2**24)
def Mx(a,b): return a if a>=b else b
def dotErr(e):
    ep=e+u*(1+e); es1=2*ep+u*(2+2*ep); es2=es1+ep
    return es2+u*(1+es2)
def hE(B,m):
    Ac=(2*u+u*u)*B+u*(1+B+(2*u+u*u)*B)
    e1=2*Fr(7,4)*Ac/m+3*Ac**2/m**2
    eq=u; e12=eq+u*(1+eq); eS=Mx(e12,eq)+u*(1+Mx(e12,eq))
    eH2=e1+eS*(1+e1); es=eH2+u*(1+eH2)
    eIv=((1+u)+es-1)/(1-es)
    Ah=Ac*(1+eIv)/m+eIv; eh=Ah+u*(1+Ah)
    d=dotErr(eh)
    E=d*(2+d)+u*(1+d)**2
    return eh,eH2,E
def epsQ(e): return u*((1+u)+(1+u)**3*(1+e)**2)+u+(2*u+u*u)*(1+u)*(1+e)**2+(3*u*(1+e)**2+2*e+e*e)
def epsG(e):
    es=epsQ(e)+u*(1+epsQ(e)); e1=(1+e)*(1+es)*(1+u)-1; eD=e1+u*(1+e1); eN=(1+e)**2*(1+u)-1
    return ((1+eN)*(1+u)+eD-1)/(1-eD)
def epsD(E,a2):
    ed=(1+u)*(E*(1+u)/a2+E+3*u+u*u)+u
    edd=(1+ed)**2*(1+u)-1; epd=(1+u)*(1+edd)*(1+u)-1
    return ((1+u)**2+epd-1)/(1-epd)
def fres(eta,cmin,delta0,tmin,kappa,ec):
    eC2=(1+ec)**2*(1+u)-1; Am=eC2+u*(1+eC2); As=eta*eta*(Am+u*(1+Am)*(2+u)); AD=As+u*(1+As)
    a=AD/delta0; et=a+u*(1+a); eEC=(1+ec)*(1+u)-1
    errNum=(eEC*eta+et)+u*((eta+1)+(eEC*eta+et)); eDen=Mx(eEC,et)+u*(1+Mx(eEC,et))
    eRs=((1+errNum/(kappa/(eta+1)))*(1+u)+eDen-1)/(1-eDen); eRs2=(1+eRs)**2*(1+u)-1
    eET=(1+et)*(1+u)-1; errPn=(ec+eET*eta)+u*((1+eta)+(ec+eET*eta)); ePd=Mx(ec,eET)+u*(1+Mx(ec,eET))
    L=cmin+eta*tmin; kP=(errPn/L+ePd)/(1-ePd); errRp=kP+u*(1+kP)
    errRp2=errRp*(2+errRp)+u*(1+errRp)**2; errSum=(eRs2+errRp2)+u*(2+eRs2+errRp2); errF=errSum/2
    Tmin=4*eta*cmin*tmin/(eta+1)**2; Fmin=Fr(1,2)*(kappa/(eta+1)**2)**2
    return (errF+u*(1+errF))/Tmin, errF/Fmin
def lobeT(eta,B,m,a2,nvmin,nlmin,ohmin,ihmin,cmin_f,delta0,tmin,kappa):
    d0=dotErr(0)
    env=d0/nvmin; enl=d0/nlmin
    eh,eH2,E=hE(B,m)
    eoh=dotErr(eh)/ohmin; eih=dotErr(eh)/ihmin
    eG=epsG(max(env,enl))
    eT,eF=fres(eta,cmin_f,delta0,tmin,kappa,eoh)
    eD=epsD(E,a2)
    eMask=((1+eG)*(1+u)-1)
    eF2=(1+eMask)*(1+eT)*(1+u)-1
    eD1=(1+eD)*(1+u)-1; eD2=(1+eD1)*(1+eoh)*(1+u)-1
    eDens=((1+eD2)*(1+u)+env-1)/(1-env)
    eF3=(1+eF2)*(1+eDens)*(1+u)-1
    eDen=(1+u)*(1+eH2)*(1+u)-1
    eJac=((1+eih)*(1+u)+eDen-1)/(1-eDen)
    eF4=(1+eF3)*(1+eJac)*(1+u)-1
    tot=((1+eF4)*(1+u)+enl-1)/(1-enl)
    return dict(env=float(env),eoh=float(eoh),eih=float(eih),eG=float(eG),eT=float(eT),eF=float(eF),eD=float(eD),E=float(E),tot=float(tot))
for name,args in (
 ("enter a2=1/2",(Fr(2,3),Fr(3,2),Fr(1,2),Fr(1,2),Fr(1,16),Fr(1,16),Fr(1,4),Fr(1,4),Fr(1,4),Fr(5,9),Fr(7,10),Fr(5,9))),
 ("enter a2=1/2 oh>=1/2",(Fr(2,3),Fr(3,2),Fr(1,2),Fr(1,2),Fr(1,16),Fr(1,16),Fr(1,2),Fr(1,2),Fr(1,2),Fr(5,9),Fr(7,10),Fr(5,9))),
 ("enter a2=1/2 oh>=1/2 nl>=1/4",(Fr(2,3),Fr(3,2),Fr(1,2),Fr(1,2),Fr(1,16),Fr(1,4),Fr(1,2),Fr(1,2),Fr(1,2),Fr(5,9),Fr(7,10),Fr(5,9))),
 ):
    print(name,{k:round(v,7) for k,v in lobeT(*args).items()})
