#!/usr/bin/env python3
"""Independent adaptive stopping and final-width acceptance checks."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import subprocess

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lake',required=True)
    ap.add_argument('--lean-dir',type=Path,required=True)
    args=ap.parse_args()
    r=subprocess.run([args.lake,'env','lean','--run','Check/VndfAdaptive.lean'],cwd=args.lean_dir,stdout=subprocess.PIPE,text=True)
    if r.returncode:
        print(r.stdout,flush=True)
        raise RuntimeError('Lean adaptive check failed')
    polys=actual=0
    for line in r.stdout.splitlines():
        f=line.split()
        if f and f[0]=='P':
            den,count,ln,ld,un,ud=map(int,f[1:]);lo,hi=Q(ln,ld),Q(un,ud)
            if count!=den*den or (lo,hi)!=(Q(1,2)-Q(1,2*den),Q(1,2)+Q(1,2*den)):
                raise RuntimeError('adaptive linear stopping/accumulation differs')
            polys+=1
        elif f and f[0]=='A':
            ident,fuel,count,ln,ld,un,ud=map(int,f[1:8]);lo,hi=Q(ln,ld),Q(un,ud)
            met=f[8]=='true'
            if not 0<=lo<=hi<=1 or met!=(hi-lo<=Q(1,5000)) or not 1<=count<=2**fuel:
                raise RuntimeError('adaptive coverage/width acceptance differs')
            if ident==2 and hi-lo>=1:
                raise RuntimeError('dependent normalization lost whole-square improvement')
            print(f'DIAGNOSTIC: full-square case={ident}, fuel={fuel}, leaves={count}, width={hi-lo} (~{float(hi-lo):.9g}), target_met={met}',flush=True)
            actual+=1
        else:print(line,flush=True)
    if (polys,actual)!=(4,4):raise RuntimeError('insufficient adaptive coverage')
    print(f'PASS: exact adaptive stopping cases={polys}, whole-square diagnostics={actual}',flush=True)

if __name__=='__main__':main()
