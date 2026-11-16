#!/usr/bin/env python3
"""Independent exact nonuniform partition coverage and weighted accumulation."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess

def expected(n,a,b,c,d):
    if not n:
        area=(b-a)*(d-c)
        return area*a*c,area*b*d,area,1
    q=a+(b-a)/3;r=(c+d)/2
    children=[expected(n-1,*box) for box in [(a,q,c,r),(a,q,r,d),(q,b,c,r),(q,b,r,d)]]
    return tuple(sum(x[k] for x in children) for k in range(4))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lake',required=True)
    ap.add_argument('--lean-dir',type=Path,required=True)
    args=ap.parse_args()
    r=subprocess.run([args.lake,'env','lean','--run','Check/VndfPartition.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean partition check failed')
    polys=ideal=leaves=0
    for line in r.stdout.splitlines():
        f=line.split()
        if f and f[0] in ('P','V'):
            i,ln,ld,un,ud=map(int,f[1:]);lo,hi=Q(ln,ld),Q(un,ud)
            if f[0]=='P':
                el,eh,area,count=expected(i,Q(0),Q(1),Q(0),Q(1))
                if (lo,hi)!=(el,eh) or area!=1 or not lo<=Q(1,4)<=hi:
                    raise RuntimeError('nonuniform parent coverage/accumulation differs')
                polys+=1;leaves+=count
            else:
                area=Q(16,2**24)**2
                if not 0<=lo<=hi<=area:raise RuntimeError('VNDF local area bound failed')
                ideal+=1
        else:print(line,flush=True)
    if (polys,ideal,leaves)!=(4,2,85):raise RuntimeError('insufficient partition coverage')
    print(f'PASS: exact adaptive partition leaves={leaves}, polynomial trees={polys}, ideal VNDF trees={ideal}',flush=True)

if __name__=='__main__':main()
