#!/usr/bin/env python3
"""Exact independent tensor midpoint budget and outward accumulation checks."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import struct
import subprocess

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lake',required=True)
    ap.add_argument('--lean-dir',type=Path,required=True)
    args=ap.parse_args()
    r=subprocess.run([args.lake,'env','lean','--run','Check/VndfMidpoint.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean midpoint check failed')
    def val(bits):return Q(struct.unpack('<f',struct.pack('<I',bits))[0])
    scale=2**48;sums={};cells=parts=0
    for line in r.stdout.splitlines():
        f=line.split()
        if f and f[0]=='M':
            n,i,j,cl,ch,lo,hi=map(int,f[1:]);a,b,c,d=Q(i,n),Q(i+1,n),Q(j,n),Q(j+1,n)
            area=(b-a)*(d-c);error=((b-a)**2+(d-c)**2)/24
            lower=area*(val(cl)-error);upper=area*(val(ch)+error)
            actual=((b**3-a**3)*(d-c)+(d**3-c**3)*(b-a))/6
            if lo!=(lower*scale).__floor__() or hi!=(upper*scale).__ceil__() or not Q(lo,scale)<=actual<=Q(hi,scale):
                raise RuntimeError('midpoint budget/quantization mismatch')
            old=sums.get(n,(0,0,Q(0),0));sums[n]=(old[0]+lo,old[1]+hi,old[2]+actual,old[3]+1);cells+=1
        elif f and f[0]=='T':
            n,lo,hi=map(int,f[1:4]);accepted=f[4]=='true';s=sums[n]
            if (lo,hi)!=(s[0],s[1]) or s[2:]!=(Q(1,3),n*n) or not Q(lo,scale)<=Q(1,3)<=Q(hi,scale):
                raise RuntimeError('midpoint partition accumulation mismatch')
            if accepted!=(hi-lo<=Q(scale,5000)) or accepted!=(n==32):raise RuntimeError('midpoint width classification mismatch')
            print(f'DIAGNOSTIC: polynomial midpoint grid={n}x{n}, certified width={Q(hi-lo,scale)} (~{float(Q(hi-lo,scale)):.9g}), target_met={accepted}',flush=True)
            parts+=1
        else:print(line,flush=True)
    if (cells,parts)!=(1109,5):raise RuntimeError('insufficient midpoint coverage')
    print(f'PASS: exact midpoint cells={cells}, partitions={parts}',flush=True)

if __name__=='__main__':main()
