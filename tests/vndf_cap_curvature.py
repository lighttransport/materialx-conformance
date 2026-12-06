#!/usr/bin/env python3
"""Independent actual VNDF cap derivatives and certified midpoint errors."""
import argparse
from pathlib import Path
import subprocess
import mpmath as mp

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lake',required=True)
    ap.add_argument('--lean-dir',type=Path,required=True)
    args=ap.parse_args()
    r=subprocess.run([args.lake,'env','lean','--run','Check/VndfCapCurvature.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean cap curvature check failed')
    mp.mp.dps=100;bands=derivatives=integrals=0
    for line in r.stdout.splitlines():
        if not line.startswith('C '):print(line,flush=True);continue
        sn,sd,j0,j1,mn,md,bn,bd=map(int,line.split()[1:])
        s=mp.mpf(sn)/sd;m=mp.mpf(mn)/md;bound=mp.mpf(bn)/bd
        a=mp.mpf(j0)/2**24;b=mp.mpf(j1)/2**24
        def z(v):return 1-(1+s)*v
        def radius(v):return mp.sqrt(1-z(v)**2)
        for v in [a,(a+b)/2,b]:
            rv=radius(v);first=(1+s)*z(v)/rv;second=-(1+s)**2/rv**3
            if rv<m or abs(second)>bound:raise RuntimeError('actual curvature escaped checked margin bound')
            if not mp.almosteq(mp.diff(radius,v),first,rel_eps=mp.mpf('1e-80'),abs_eps=mp.mpf('1e-80')):
                raise RuntimeError('first derivative formula mismatch')
            if not mp.almosteq(mp.diff(radius,v,2),second,rel_eps=mp.mpf('1e-80'),abs_eps=mp.mpf('1e-80')):
                raise RuntimeError('second derivative formula mismatch')
            derivatives+=2
        def primitive(t):return (t*mp.sqrt(1-t*t)+mp.asin(t))/2
        actual=(primitive(z(a))-primitive(z(b)))/(1+s)
        midpoint=(b-a)*radius((a+b)/2);error=bound*(b-a)**3/24
        if abs(actual-midpoint)>error:raise RuntimeError('actual cap midpoint integral escaped certificate')
        if not mp.almosteq(mp.quad(radius,[a,b]),actual,rel_eps=mp.mpf('1e-80'),abs_eps=mp.mpf('1e-80')):
            raise RuntimeError('analytic cap integral mismatch')
        integrals+=1;bands+=1
    if (bands,derivatives,integrals)!=(24,144,24):raise RuntimeError('insufficient actual curvature coverage')
    print(f'PASS: 100-digit actual cap bands={bands}, derivative checks={derivatives}, midpoint integral checks={integrals}',flush=True)

if __name__=='__main__':main()
