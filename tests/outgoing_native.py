#!/usr/bin/env python3
"""Strict local NDF directions: exact Lean/native replay and rational norm checks."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def value(bits):return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args();cc=shutil.which('cc')
    if not cc:return 77
    rows=subprocess.run([str(args.oracle),'--rows'],check=True,stdout=subprocess.PIPE).stdout
    accepted=0;scatter_accepted=0;positive_rejections=0
    def dot(v,w):return sum(value(a)*value(b) for a,b in zip(v,w))
    for line in rows.decode().splitlines():
        tag,*fields=line.split();f=list(map(int,fields))
        if tag=='O':
            eta,reflected,nx,ny,nz,vx,vy,vz,hx,hy,hz,valid,kind,x,y,z,c,dv,dl,du,sin2=f
            if valid:
                norm=dot((x,y,z),(x,y,z));hemi=dot((x,y,z),(nx,ny,nz))
                radius=Fraction(1,2**11 if kind==0 else 2**15)
                if abs(norm-1)>radius or (hemi<=0 if reflected else hemi>=0):raise RuntimeError('outgoing geometry failed')
                if kind==2 and eta!=0x3f800000:raise RuntimeError('non-unit eta reached delta')
                if kind==1 and (eta==0x3f800000 or 1-value(eta)**2*(1-value(c)**2)<=0):raise RuntimeError('uncertified Snell transmission')
                accepted+=1
        elif tag=='S':
            factor,alpha,eta,nx,ny,nz,az,rad,branch,valid,kind,x,y,z,weight,pv,pw=f
            if valid:
                if not pv or weight!=pw or value(weight)<0 or abs(dot((x,y,z),(x,y,z))-1)>Fraction(1,2**11):
                    raise RuntimeError('scatter changed parent power or direction bound')
                hemi=dot((x,y,z),(nx,ny,nz))
                if (hemi<=0 if kind==0 else hemi>=0):raise RuntimeError('scatter hemisphere failed')
                scatter_accepted+=1
            elif pv and value(pw)>0:positive_rejections+=1
        else:raise RuntimeError('unknown row')
    print(f'PASS: {accepted} outgoing and {scatter_accepted} scatter exact rational geometry/power bounds; {positive_rejections} positive-power rejections',flush=True)
    for source in args.source:
        subprocess.run([str(args.oracle),'--check',str(source/'verified_outgoing_program.h')],check=True)
    with tempfile.TemporaryDirectory(prefix='ndf-direction-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_direction.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'direction-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('outgoing_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
