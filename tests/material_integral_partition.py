#!/usr/bin/env python3
"""Direct material integral leaves, exact partition coverage and width guards."""
import argparse
from fractions import Fraction
from pathlib import Path
import subprocess
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--oracle',type=Path,required=True)
a=p.parse_args()
r=subprocess.run([str(a.oracle)],text=True,stdout=subprocess.PIPE,check=True)
rows={}
for line in r.stdout.splitlines():
 if not line.startswith('P '):
  print(line,flush=True)
  continue
 _,label,ln,ld,un,ud=line.split()
 if label in rows:raise RuntimeError('duplicate partition record')
 rows[label]=(Fraction(int(ln),int(ld)),Fraction(int(un),int(ud)))
if set(rows)!={'midpoint','mixed','whole'}:raise RuntimeError('missing partition coverage')
ml,mu=rows['midpoint'];hl,hu=rows['mixed'];wl,wu=rows['whole']
if not ml<=hl<=hu<=mu:raise RuntimeError('mixed intersection lost midpoint enclosure')
if not 0<=wl<=wu<=1:raise RuntimeError('whole-square passivity bound lost')
if not wl>=hl or not wu<=1-Fraction(1,1024**2)+hu:raise RuntimeError('whole partition discarded the certified midpoint patch')
if not wu-wl>Fraction(1,5000):raise RuntimeError('coarse whole-square falsely met precision target')
if not (hu-hl)*1024**2<Fraction(1,5000):raise RuntimeError('local midpoint improvement lost')
print(f'PASS: native exact integral partition regression; local normalized width={float((hu-hl)*1024**2):.9g}, whole-square width={float(wu-wl):.9g}')
