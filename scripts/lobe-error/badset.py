import math, sys
def fd(c,e):
    s=e*e*(1-c*c)
    if s>=1: return 1.0
    t=math.sqrt(1-s); rs=(e*c-t)/(e*c+t); rp=(c-e*t)/(c+e*t); return .5*(rs*rs+rp*rp)
def Dg(nh,a):
    if nh<=0: return 0.0
    a2=a*a; h2=min(nh*nh,1.0); d=(1-h2)+a2*h2; return a2/(math.pi*d*d)
def Gg(v,l,a):
    a2=a*a; lv=math.sqrt(a2+(1-a2)*v*v); ll=math.sqrt(a2+(1-a2)*l*l); return 2*v*l/(v*ll+l*lv)
def integrate(eta,a,mu,N=600,M=240):
    """Transmission lobe albedo split by direction classes (entering, eta=n_i/n_t<1). wi below the surface."""
    wo=(math.sqrt(1-mu*mu),0.0,mu)
    tot=0.0; bad_nl=0.0; bad_oh=0.0; bad_ih=0.0; bad_any=0.0
    for i in range(N):
        ml=(i+.5)/N          # nl = cos of transmitted dir
        sl=math.sqrt(1-ml*ml)
        for j in range(M):
            ph=2*math.pi*(j+.5)/M
            wi=(sl*math.cos(ph),sl*math.sin(ph),-ml)
            hx=wo[0]+wi[0]/eta; hy=wi[1]/eta; hz=wo[2]+wi[2]/eta
            h2=hx*hx+hy*hy+hz*hz; hl=math.sqrt(h2)
            hx,hy,hz=hx/hl,hy/hl,hz/hl
            if hz<0: hx,hy,hz=-hx,-hy,-hz
            nv=wo[2]; nl=ml; nh=hz
            oh=wo[0]*hx+wo[2]*hz; ih=wi[0]*hx+wi[1]*hy+wi[2]*hz
            if not (nh>0 and oh>0 and ih<0): continue
            F=fd(oh,eta)
            if F>=1: continue
            root=math.sqrt(a*a+(1-a*a)*nv*nv); g1=2*nv/(nv+root)
            dens=Dg(nh,a)*g1*oh/nv; jac=-ih/(eta*eta*h2)
            f=Gg(nv,nl,a)/g1*(1-F)*dens*jac/nl
            w=f*nl*(1.0/N)*(2*math.pi/M)*(ml/ (ml)) # d(omega)=dml*dphi, integrand f*nl
            # dω = d(cos)·dφ with cos=ml
            tot+=w
            if nl<1/16: bad_nl+=w
            if oh<.5: bad_oh+=w
            if -ih<.5: bad_ih+=w
            if nl<1/16 or oh<.5 or -ih<.5: bad_any+=w
    return tot,bad_nl,bad_oh,bad_ih,bad_any
for a in (0.7072,0.85,1.0):
    for mu in (0.5,0.9):
        T,bn,bo,bi,ba=integrate(2/3,a,mu)
        print("alpha=%.3f mu=%.1f  T=%.4f  bad nl<1/16: %.2e  oh<1/2: %.2e  |ih|<1/2: %.2e  any: %.2e (%.2f%% of T)"%(a,mu,T,bn,bo,bi,ba,100*ba/T if T>0 else 0))
