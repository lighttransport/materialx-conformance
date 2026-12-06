import math, sys
mu=float(sys.argv[1]); alpha=float(sys.argv[2]); RHO=1e-3
sv=math.sqrt(1-mu*mu); rx,rz=alpha*sv,mu; n=math.hypot(rx,rz); sx,sz=rx/n,rz/n
def ivmul(a,b):
    p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]; return (min(p),max(p))
def sq(a):
    lo,hi=a
    if lo<=0<=hi: return (0,max(lo*lo,hi*hi))
    return (min(lo*lo,hi*hi),max(lo*lo,hi*hi))
def cosiv(p0,p1):  # cos on [p0,p1] subset [0,pi] (symmetry)
    return (math.cos(p1),math.cos(p0))
def box_safe(u0,u1,p0,p1):
    # hz range
    hz=((1-u1)*(1+sz),(1-u0)*(1+sz))
    z=(hz[0]-sz,hz[1]-sz)
    r2=(1-sq(z)[1],1-sq(z)[0]); r2=(max(r2[0],0),max(r2[1],0))
    rad=(math.sqrt(r2[0]),math.sqrt(r2[1]))
    t=cosiv(p0,p1)
    # N = alpha*rad*sv*t + alpha*sx*sv + hz*mu ; lower bound of N
    term=ivmul((alpha*rad[0]*sv,alpha*rad[1]*sv),t)
    N=(term[0]+alpha*sx*sv+hz[0]*mu, term[1]+alpha*sx*sv+hz[1]*mu)
    C=(alpha**2*(r2[0]+sx*sx)+hz[0]**2, alpha**2*(r2[1]+sx*sx)+hz[1]**2)
    D=(2*alpha**2*rad[0]*sx,2*alpha**2*rad[1]*sx)
    Dt=ivmul(D,t)
    S=(C[0]+Dt[0],C[1]+Dt[1]); S=(max(S[0],0),S[1])
    # safe if N_lo >= RHO*sqrt(S_hi)
    return N[0]>=RHO*math.sqrt(S[1])
area=0.0; nbox=0; stack=[(0.0,1.0,0.0,math.pi,0)]; maxd=int(sys.argv[3]) if len(sys.argv)>3 else 40
total=1.0*math.pi
while stack:
    u0,u1,p0,p1,d=stack.pop()
    if box_safe(u0,u1,p0,p1): continue
    if d>=maxd:
        area+=(u1-u0)*(p1-p0)/total; nbox+=1; continue
    if (d%2==0):
        um=(u0+u1)/2; stack+= [(u0,um,p0,p1,d+1),(um,u1,p0,p1,d+1)]
    else:
        pm=(p0+p1)/2; stack+= [(u0,u1,p0,pm,d+1),(u0,u1,pm,p1,d+1)]
print(f"mu={mu} alpha={alpha} depth={maxd} undecided_area={area:.3e} boxes={nbox}")
