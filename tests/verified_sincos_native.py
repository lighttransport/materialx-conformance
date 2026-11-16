#!/usr/bin/env python3
"""Match generated sin/cos constants and exact model bits, then check MPFR accuracy."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle',type=Path,required=True)
    ap.add_argument('--source',action='append',required=True)
    args=ap.parse_args()
    cc=shutil.which('cc')
    if not cc:
        return 77
    header=subprocess.check_output([str(args.oracle),'--header'])
    with tempfile.TemporaryDirectory(prefix='verified-sincos-') as tmp:
        rows=Path(tmp)/'rows.txt'
        with rows.open('wb') as stream:
            subprocess.run([str(args.oracle)],stdout=stream,check=True)
        for index,source in enumerate(args.source):
            source=Path(source)
            if (source/'verified_trig_constants.h').read_bytes()!=header:
                raise SystemExit(f'{source}: generated trig constant drift')
            binary=Path(tmp)/f'replay{index}'
            subprocess.run([cc,'-std=c11','-O2','-Wall','-Wextra','-fno-fast-math',
                '-frounding-math','-ffp-contract=off','-I',str(source),
                str(Path(__file__).with_name('verified_sincos_replay.c')),
                str(source/'verified_float.c'),str(source/'verified_math.c'),
                '-lmpfr','-lgmp','-lm','-o',str(binary)],check=True)
            with rows.open('rb') as stream:
                result=subprocess.run([str(binary)],stdin=stream)
            if result.returncode:
                return result.returncode
            # Compile evaluator and adapter separately: the exact trig schedule
            # is strict regardless of the host evaluator's optimization flags.
            graph_binary=Path(tmp)/f'graph{index}'
            objects=[]
            strict={'verified_float.c','verified_math.c','verified_eval.c'}
            sources=[Path(__file__).with_name('verified_graph_math.c'),
                Path(__file__).with_name('verified_texture_stub.c')]
            sources += [source/name for name in ('mtlx_doc.c','mtlx_xml.c','mtlx_eval.c','color.c',
                'verified_float.c','verified_math.c','verified_eval.c')]
            for n,unit in enumerate(sources):
                obj=Path(tmp)/f'graph{index}-{n}.o'
                flags=['-fno-fast-math','-frounding-math','-ffp-contract=off'] if unit.name in strict else []
                subprocess.run([cc,'-std=c11','-O2','-D_POSIX_C_SOURCE=200809L','-I',str(source),
                    *flags,'-c',str(unit),'-o',str(obj)],check=True)
                objects.append(str(obj))
            subprocess.run([cc,*objects,'-lm','-o',str(graph_binary)],check=True)
            subprocess.run([str(graph_binary)],check=True)

    return 0

if __name__=='__main__':
    raise SystemExit(main())
