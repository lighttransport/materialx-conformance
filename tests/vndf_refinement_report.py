#!/usr/bin/env python3
"""Measure common real/finite VNDF response widths under cell refinement."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess


def main():
    root=Path(__file__).resolve().parents[1]
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lake',default='lake')
    ap.add_argument('--input-log',type=Path)
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    if args.input_log:
        lines=args.input_log.read_text().splitlines()
    else:
        result=subprocess.run([args.lake,'env','lean','--run','Check/VndfRefinement.lean'],
                              cwd=root/'verif/lean',stdout=subprocess.PIPE,text=True)
        if result.returncode:
            print(result.stdout,flush=True)
            raise RuntimeError('Lean refinement measurement failed')
        lines=result.stdout.splitlines()
    rows=[]
    for line in lines:
        if not line.startswith('D '):continue
        f=list(map(int,line.split()[1:]))
        if len(f)!=12:raise RuntimeError('invalid refinement measurement record')
        names=['finite_direction_error','ideal_variation','half_tube_radius','joint_width','prepared_singleton_width']
        values=[Fraction(f[i],f[i+1]) for i in range(2,12,2)]
        row={'case':f[0],'grid_span':f[1]}
        row.update({name:{'exact':str(q),'approximate':float(q)} for name,q in zip(names,values)})
        row['joint_width_meets_2e_4']=values[3]<=Fraction(1,5000)
        rows.append(row)
    if len(rows)!=12:raise RuntimeError('incomplete refinement measurement')
    sources=['verif/lean/Check/VndfRefinement.lean','verif/lean/MtlxSpec/VndfHalfBox.lean',
             'verif/lean/MtlxSpec/VndfDirectionCell2D.lean','verif/lean/MtlxSpec/VndfCellRationalBound.lean',
             'verif/lean/MtlxSpec/HalfCellResponse.lean']
    report={'purpose':'Diagnostic evidence; not an albedo or numerical-reserve certificate',
            'target_joint_width':'1/5000','rows':rows,
            'source_sha256':{p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in sources}}
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')
    print('case span finite-error variation joint-width prepared-singleton target-met')
    for row in rows:
        val=lambda name:row[name]['approximate']
        print(f"{row['case']} {row['grid_span']} {val('finite_direction_error'):.9g} "
              f"{val('ideal_variation'):.9g} {val('joint_width'):.9g} "
              f"{val('prepared_singleton_width'):.9g} {row['joint_width_meets_2e_4']}")


if __name__=='__main__':main()
