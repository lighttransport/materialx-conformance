"""Float-transfer feasibility: per-box rho' = rho + eps(box) from the existing Lean theorem
`certifiedVndfHalf_cell_direction_error` (VndfCellDirection.lean):
 |half_f - half_ideal|_k <= 2^-16 + 2*sqrt(Esq(Er)) / |raw_f|,  Er = min(1/256, (29/4194304)/m), m <= ideal radial,
 Esq(Er) = 2*(alpha*(Er+52/2^24)+9/2^24)^2 + (49/2^24)^2   (isotropic ax=ay=alpha),
 |raw_f| >= sqrt(Slo) - sqrt(Esq); cos error <= sqrt(2)*bound + 2^-22 (dot rounding).
Run from this directory: python3 spike_float_transfer.py"""
import math, heapq
from spike_cap_mass_regions import *
def safe_box(P,rho,al_f,u0,u1,a,b):
    hl=(1-u1)*(1+P['szl']); hh=(1-u0)*(1+P['szh'])
    zl,zh=hl-P['szh'],hh-P['szl']; dd=max(Q(0),zl,-zh); r2=1-dd*dd
    rh=Q(0) if r2<=0 else sqrt_hi(r2)
    mm=min(a,Q(1)); tlo=-(1-mm**2/2+5*mm**4/96); thi=min(Q(1),b*b/2-1); tneg=min(tlo,Q(0))
    ml=max(abs(zl),abs(zh)); rl2=1-ml*ml; rl=sqrt_lo(rl2) if rl2>0 else Q(0)
    al=P['alh']
    Nlo=al*P['svh']*tneg*rh+al*P['sxl']*P['svl']+hl*P['mul']
    Shi=al**2*(rh**2+P['sxh']**2)+hh**2+2*al**2*max(rh*P['sxh']*thi,rl*P['sxl']*thi)
    Slo=al**2*(rl**2+P['sxl']**2)+hl**2+2*al**2*min(rh*P['sxh']*tlo,rl*P['sxl']*tlo)
    if Slo<=0 or Nlo<0: return False
    # float transfer eps for this box
    rlf=float(rl); Er=min(1/256,(29/4194304)/rlf) if rlf>0 else 1/256
    Esq=2*(al_f*(Er+52/2**24)+9/2**24)**2+(49/2**24)**2
    L=math.sqrt(float(Slo))-math.sqrt(Esq)
    if L<=0: return False
    eps=math.sqrt(2)*(1/65536+2*math.sqrt(Esq)/L)+2**-22
    rho2=Q(rho)+Q(eps).limit_denominator(10**9)
    return rho2**2*Shi<=Nlo**2
def bound(al,mu,rho,cap=3000):
    P=rparams(al,al,mu,mu); alf=float(al)
    def area(bx): return max(Q(0),bx[1]-bx[0])*max(Q(0),bx[3]-bx[2])
    root=(Q(0),Q(1),Q(0),Q(4)); heap=[]; tot=Q(0)
    if not safe_box(P,rho,alf,*root): heap.append((-area(root),0,root)); tot=area(root)
    cnt=0
    while heap and tot/3>Q(12,100000) and cnt<cap:
        _,_,bx=heapq.heappop(heap); u0,u1,a,b=bx; best=None
        for ax in 'UP':
            if ax=='U': mid=(u0+u1)/2; hs=[(u0,mid,a,b),(mid,u1,a,b)]
            else: mid=(a+b)/2; hs=[(u0,u1,a,mid),(u0,u1,mid,b)]
            bad=[h for h in hs if not safe_box(P,rho,alf,*h)]
            rem=sum(area(h) for h in bad)
            if best is None or rem<best[0]: best=(rem,bad)
        rem,bad=best; tot+=rem-area(bx); cnt+=1
        for h in bad: heapq.heappush(heap,(-area(h),cnt,h))
    return float(tot/3),cnt
for al,mu in [(Q(3,20),Q(1,16)),(Q(3,20),Q(1,2)),(Q(3,10),Q(1,4)),(Q(3,5),Q(1,8)),(Q(1),Q(1,2)),(Q(1),Q(1))]:
    print(float(al),float(mu),bound(al,mu,Q(1,1000)))
