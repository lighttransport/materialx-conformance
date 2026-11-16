#!/usr/bin/env python3
"""Exact Lean/native VNDF stage replay; strict hosts and finite norm checks."""
import argparse
from fractions import Fraction
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import mpmath as mp


def value(bits):
    return Fraction(struct.unpack('<f',struct.pack('<I',bits))[0])


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',type=Path,action='append',required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc:return 77
    rows=subprocess.run([str(args.oracle)],check=True,stdout=subprocess.PIPE).stdout
    mp.mp.dps=100
    accepted=bulk=rejected=0
    snell_checks=snell_roots=snell_tir=snell_transmission=0
    reflection_checks=horizon_positive=horizon_nonpositive=0
    max_reflection=mp.mpf(0)
    refined_count=0
    best_ratio=mp.mpf(1)
    max_direction=mp.mpf(0)
    max_normalization=mp.mpf(0)
    def exact(bits):
        q=value(bits)
        return mp.mpf(q.numerator)/q.denominator
    def normalize(v):
        length=mp.sqrt(sum(x*x for x in v))
        return [x/length for x in v]
    for line in rows.decode().splitlines():
        tag,*numbers=line.split()
        if tag!='V' or len(numbers)!=27:raise RuntimeError('invalid oracle record')
        fields=list(map(int,numbers)); certified,valid=fields[7:9];out=fields[9:]
        if not valid:
            rejected+=1
            if out!=[0x7fc00000]*18 or certified:raise RuntimeError('invalid rejection trace')
            continue
        accepted+=1
        if any((x&0x7fffffff)>=0x7f800000 for x in out):raise RuntimeError('nonfinite accepted stage')
        if value(out[16])<=0 or value(out[17])<=0:raise RuntimeError('nonpositive length')
        if certified:
            bulk+=1
            if abs(sum(value(x)**2 for x in out[9:12])-1)>Fraction(1,32768):
                raise RuntimeError('certified bulk half norm bound failed')
            ax,ay=map(exact,fields[:2]);view=list(map(exact,fields[2:5]))
            stretched=normalize([ax*view[0],ay*view[1],view[2]])
            u,v=map(exact,out[12:14]);phase=2*mp.pi*u
            z=(1-v)*(1+stretched[2])-stretched[2]
            radius=mp.sqrt(max(mp.mpf(0),1-z*z))
            cap=[radius*mp.cos(phase),radius*mp.sin(phase),z]
            reference=normalize([ax*(cap[0]+stretched[0]),ay*(cap[1]+stretched[1]),
                                 max(mp.mpf(0),cap[2]+stretched[2])])
            decoded_raw=list(map(exact,out[6:9]));half=list(map(exact,out[9:12]))
            decoded_direction=normalize(decoded_raw)
            rounding=max(abs(a-b) for a,b in zip(half,decoded_direction))
            if rounding>mp.mpf(1)/65536:raise RuntimeError('normalization direction error failed')
            base=mp.mpf(1)/256+mp.mpf(52)/16777216
            errors=[ax*base+mp.mpf(9)/16777216,ay*base+mp.mpf(9)/16777216,mp.mpf(49)/16777216]
            bound=mp.mpf(1)/65536+2*mp.sqrt(sum(x*x for x in errors))/mp.sqrt(sum(x*x for x in decoded_raw))
            direction=max(abs(a-b) for a,b in zip(half,reference))
            if direction>bound:raise RuntimeError('ideal VNDF direction error failed')
            radial_error=min(mp.mpf(1)/256,(mp.mpf(29)/4194304)/radius) if radius>0 else mp.mpf(1)/256
            if abs(exact(out[15])-radius)>radial_error:
                raise RuntimeError('cell-sensitive radial error failed')
            base=radial_error+mp.mpf(52)/16777216
            cell_errors=[ax*base+mp.mpf(9)/16777216,ay*base+mp.mpf(9)/16777216,mp.mpf(49)/16777216]
            cell_bound=mp.mpf(1)/65536+2*mp.sqrt(sum(x*x for x in cell_errors))/mp.sqrt(sum(x*x for x in decoded_raw))
            if direction>cell_bound:raise RuntimeError('cell-sensitive VNDF direction error failed')
            if cell_bound>bound:raise RuntimeError('cell-sensitive bound widened global bound')
            if cell_bound<bound:refined_count+=1
            best_ratio=min(best_ratio,cell_bound/bound)
            if cell_bound<=1 and all(abs(x)<=1 for x in view):
                def reflect(h):
                    d=sum(a*b for a,b in zip(view,h))
                    return [2*d*x-vx for x,vx in zip(h,view)]
                ideal_r=reflect(reference);decoded_r=reflect(half)
                reflected_error=max(abs(a-b) for a,b in zip(ideal_r,decoded_r))
                reflection_bound=18*cell_bound
                if reflected_error>reflection_bound:raise RuntimeError('reflection transfer failed')
                reflection_checks+=1;max_reflection=max(max_reflection,reflected_error)
                if ideal_r[2]>reflection_bound:
                    if decoded_r[2]<=0:raise RuntimeError('positive reflection horizon transfer failed')
                    horizon_positive+=1
                if ideal_r[2]+reflection_bound<=0:
                    if decoded_r[2]>0:raise RuntimeError('nonpositive reflection horizon transfer failed')
                    horizon_nonpositive+=1
            c=sum(a*b for a,b in zip(view,reference))
            if cell_bound<=1 and 0<=c<=1 and all(abs(x)<=1 for x in view):
                ca=min(mp.mpf(1),max(mp.mpf(0),sum(a*b for a,b in zip(view,half))))
                delta=3*cell_bound
                if abs(ca-c)>delta:raise RuntimeError('clamped incidence transfer failed')
                for eta in [mp.mpf('0.5'),mp.mpf(1),mp.mpf('1.5'),mp.mpf(2)]:
                    g=1-eta**2*(1-c*c);ga=1-eta**2*(1-ca*ca);E=2*eta**2*delta
                    if abs(ga-g)>E:raise RuntimeError('Snell discriminant transfer failed')
                    snell_checks+=1
                    if g>E:
                        if ga<=0:raise RuntimeError('Snell transmission margin failed')
                        snell_transmission+=1
                    if g+E<=0:
                        if ga>0:raise RuntimeError('Snell TIR margin failed')
                        snell_tir+=1
                    if g>0 and ga>=0:
                        m=mp.sqrt(g)/2;root_error=E/m
                        if abs(mp.sqrt(ga)-mp.sqrt(g))>root_error:
                            raise RuntimeError('Snell root transfer failed')
                        scale=eta*c-mp.sqrt(g);scale_a=eta*ca-mp.sqrt(ga)
                        raw=[scale*x-eta*vx for x,vx in zip(reference,view)]
                        raw_a=[scale_a*x-eta*vx for x,vx in zip(half,view)]
                        raw_bound=2*(eta*delta+root_error)+(eta+1)*cell_bound
                        if max(abs(a-b) for a,b in zip(raw,raw_a))>raw_bound:
                            raise RuntimeError('Snell raw transmission transfer failed')
                        snell_roots+=1
            max_direction=max(max_direction,direction);max_normalization=max(max_normalization,rounding)
    if accepted<100 or bulk<50 or rejected<10:raise RuntimeError('insufficient acceptance/domain coverage')
    print(f'PASS: VNDF oracle accepted={accepted}, certified-bulk={bulk}, rejected={rejected}',flush=True)
    print(f'PASS: 100-digit direction checks; maxima ideal={float(max_direction):.9g}, normalization={float(max_normalization):.9g}',flush=True)
    print(f'PASS: refined bounds improved {refined_count}/{bulk}; best bound ratio={float(best_ratio):.9g}',flush=True)
    if reflection_checks<50 or horizon_positive<10 or horizon_nonpositive<10:
        raise RuntimeError('insufficient reflection/horizon coverage')
    print(f'PASS: reflection transfer={reflection_checks}, horizon positive={horizon_positive}, nonpositive={horizon_nonpositive}, max error={float(max_reflection):.9g}',flush=True)
    if min(snell_checks,snell_roots,snell_tir,snell_transmission)<10:
        raise RuntimeError('insufficient Snell transfer coverage')
    print(f'PASS: Snell discriminants={snell_checks}, roots/raw={snell_roots}, TIR margins={snell_tir}, transmission margins={snell_transmission}',flush=True)
    with tempfile.TemporaryDirectory(prefix='vndf-native-') as tmp:
        work=Path(tmp)
        for index,source in enumerate(args.source):
            inputs=[source/name for name in ['verified_float.c','verified_math.c','verified_bounds.c',
                'verified_ranges.c','verified_fixed.c','verified_normal.c','verified_vndf.c']]
            for variant,flags in [('optimized',['-O2']),('ubsan',['-O1','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
                binary=work/f'vndf-{index}-{variant}'
                subprocess.run([cc,'-std=c11',*flags,'-Wall','-Wextra','-Werror','-fno-fast-math',
                    '-frounding-math','-ffp-contract=off','-I',str(source),
                    str(Path(__file__).with_name('vndf_native_replay.c')),*map(str,inputs),'-lm','-o',str(binary)],check=True)
                subprocess.run([str(binary)],input=rows,check=True)
    return 0


if __name__=='__main__':raise SystemExit(main())
