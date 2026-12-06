import sys
src=open(__import__('pathlib').Path(__file__).with_name('gen_cap_mass_tree.py')).read().replace('if __name__ == "__main__":\n    main()\n','')
ns={}; exec(src,ns)
Q=ns['Q']; sqrt_lo=ns['sqrt_lo']; sqrt_hi=ns['sqrt_hi']; fl=ns['fl']; ce=ns['ce']; RHO=ns['RHO']
def rparams(all_,alh,mul,muh):
    svl=sqrt_lo(1-muh*muh); svh=sqrt_hi(1-mul*mul)
    nl=sqrt_lo(all_**2+mul**2*(1-alh**2)); nh=sqrt_hi(alh**2+muh**2*(1-all_**2))
    return dict(all=all_,alh=alh,mul=mul,muh=muh,rho=RHO,svl=svl,svh=svh,
      sxl=fl(all_*svl/nh),sxh=ce(alh*svh/nl),szl=fl(mul/nh),szh=ce(muh/nl),nl=nl,nh=nh)
def safe(P,u0,u1,a,b):
    hl=(1-u1)*(1+P['szl']); hh=(1-u0)*(1+P['szh'])
    zl,zh=hl-P['szh'],hh-P['szl']; dd=max(Q(0),zl,-zh); r2=1-dd*dd
    rh=Q(0) if r2<=0 else sqrt_hi(r2)
    m=min(a,Q(1)); tlo=-(1-m**2/2+5*m**4/96); thi=min(Q(1),b*b/2-1); tneg=min(tlo,Q(0))
    ml=max(abs(zl),abs(zh)); rl2=1-ml*ml; rl=sqrt_lo(rl2) if rl2>0 else Q(0)
    Nlo=P['alh']*P['svh']*tneg*rh+P['all']*P['sxl']*P['svl']+hl*P['mul']
    Shi=P['alh']**2*(rh**2+P['sxh']**2)+hh**2+2*max(P['alh']**2*rh*P['sxh']*thi,P['all']**2*rl*P['sxl']*thi)
    ok=Nlo>=0 and RHO**2*Shi<=Nlo**2
    return (rh,rl) if ok else None
ns['safe']=safe
import heapq
def greedy(P,target,cap=3000):
    ns['safe']=safe
    cnt=0
    def area(bx): return max(Q(0),bx[1]-bx[0])*max(Q(0),bx[3]-bx[2])
    def mk(bx): return (bx, safe(P,*bx) is not None)
    heap=[]; leaves=1
    root=(Q(0),Q(1),Q(0),Q(4))
    tot=Q(0)
    if safe(P,*root) is None: heap.append((-area(root),0,root)); tot=area(root)
    while heap and tot/3>target and cnt<cap:
        _,_,bx=heapq.heappop(heap); u0,u1,a,b=bx
        best=None
        for ax in 'UP':
            if ax=='U': m=(u0+u1)/2; hs=[(u0,m,a,b),(m,u1,a,b)]
            else: m=(a+b)/2; hs=[(u0,u1,a,m),(u0,u1,m,b)]
            bad=[h for h in hs if safe(P,*h) is None]
            rem=sum(area(h) for h in bad)
            if best is None or rem<best[0]: best=(rem,hs,bad)
        rem,hs,bad=best; tot+=rem-area(bx); leaves+=1; cnt+=1
        for h in bad: heapq.heappush(heap,(-area(h),cnt,h))
    return float(tot/3),cnt
if __name__=="__main__":
    for reg in [(Q(3,20),Q(3,20),Q(1,16),Q(1,16)),(Q(3,20),Q(3,10),Q(1,16),Q(1,8)),(Q(3,20),Q(3,20),Q(1,16),Q(1,8)),(Q(3,20),Q(3,10),Q(1,16),Q(1,16)),(Q(3,5),Q(1),Q(1,2),Q(1)),(Q(3,10),Q(3,5),Q(1,4),Q(1,2))]:
        print([str(x) for x in reg], greedy(rparams(*reg),Q(12,100000)))
