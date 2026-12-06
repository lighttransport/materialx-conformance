#!/usr/bin/env python3
"""Exact independent rational rectangle mass, polynomial, and Q2^48 checks."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lake',required=True)
    ap.add_argument('--lean-dir',type=Path,required=True)
    args=ap.parse_args()
    r=subprocess.run([args.lake,'env','lean','--run','Check/VndfRectangleIntegral.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean rectangle check failed')
    sums={};cells=parts=0;scale=2**48
    for line in r.stdout.splitlines():
        f=line.split()
        if not f:continue
        if f[0]=='R':
            n,i,j,lo,hi=map(int,f[1:])
            a,b,c,d=Q(i,n),Q(i+1,n),Q(j,n),Q(j+1,n)
            area=(b-a)*(d-c);lower=area*a*c;upper=area*b*d
            actual=(b*b-a*a)*(d*d-c*c)/4
            if lo!=(lower*scale).__floor__() or hi!=(upper*scale).__ceil__():
                raise RuntimeError('outward rectangle quantization differs')
            if not Q(lo,scale)<=actual<=Q(hi,scale):raise RuntimeError('exact integral escaped')
            old=sums.get(n,(0,0,Q(0),Q(0),0))
            sums[n]=(old[0]+lo,old[1]+hi,old[2]+area,old[3]+actual,old[4]+1)
            cells+=1
        elif f[0]=='S':
            n,lo,hi=map(int,f[1:]);s=sums[n]
            if (lo,hi)!=(s[0],s[1]) or s[2:]!=(1,Q(1,4),n*n):
                raise RuntimeError('rectangle partition accumulation differs')
            parts+=1
        else:print(line,flush=True)
    if (cells,parts)!=(85,4):raise RuntimeError('insufficient rectangle coverage')
    print(f'PASS: exact rational rectangle cells={cells}, partitions={parts}',flush=True)

if __name__=='__main__':main()
