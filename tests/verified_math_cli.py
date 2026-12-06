#!/usr/bin/env python3
"""Exercise opt-in strict graph math through both renderer CLIs and CPU integrators."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

MTLX='''<materialx version="1.39">
<unifiednoise3d name="n" type="float"><input name="jitter" type="float" value=".3"/></unifiednoise3d>
<surface_unlit name="s" type="surfaceshader"><input name="emission" type="float" value="1"/><input name="emission_color" type="color3" nodename="n"/></surface_unlit>
<surfacematerial name="m" type="material"><input name="surfaceshader" type="surfaceshader" nodename="s"/></surfacematerial>
</materialx>'''
OBJ='''v -2 -2 0
v 2 -2 0
v 2 2 0
v -2 2 0
vn 0 0 1
f 1//1 2//1 3//1
f 1//1 3//1 4//1
'''
MARKER='MaterialX graph math: strict binary32 sine/cosine'


def render(command, output, strict):
    result=subprocess.run(command,capture_output=True,text=True,timeout=90)
    if result.returncode:
        raise RuntimeError(f'render failed: {result.stderr[-5000:]}')
    if (MARKER in result.stderr)!=strict:
        raise AssertionError('CLI did not report the requested graph math mode')
    data=output.read_bytes()
    if data[:8]!=b'\x89PNG\r\n\x1a\n' or struct.unpack_from('>II',data,16)!=(16,16):
        raise AssertionError('renderer did not produce a 16x16 PNG')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lightrt',type=Path,required=True)
    ap.add_argument('--lightusd',type=Path,required=True)
    args=ap.parse_args()
    if not args.lightrt.is_file() or not args.lightusd.is_file():
        print('renderer executable unavailable')
        return 77
    with tempfile.TemporaryDirectory(prefix='verified-math-cli-') as tmp:
        root=Path(tmp)
        material=root/'noise.mtlx'; material.write_text(MTLX)
        mesh=root/'plane.obj'; mesh.write_text(OBJ)
        for backend in ('cpu','cpu-wavefront'):
            for strict in (False,True):
                png=root/f'rt-{backend}-{strict}.png'
                command=[str(args.lightrt),'--obj',str(mesh),'--mtlx',str(material),
                    '--w','16','--h','16','--spp','1','--bounces','1','--threads','1',
                    '--cam-eye','0,0,5','--cam-target','0,0,0','--hide-env',
                    '--backend',backend,'--out',str(root/'frame.exr'),'--srgb',str(png)]
                if strict: command.append('--verified-math')
                render(command,png,strict)
        for pathtrace in (False,True):
            for strict in (False,True):
                png=root/f'usd-{pathtrace}-{strict}.png'
                command=[str(args.lightusd),'--mtlx',str(material),str(png),
                    '--width','16','--height','16','-threads','1']
                if pathtrace: command+=['--path-trace','--pt-samples','1']
                if strict: command.append('--verified-math')
                render(command,png,strict)
        invalid=subprocess.run([str(args.lightusd),'--verified-math','unused.usda',str(root/'bad.png')],
            capture_output=True,text=True,timeout=20)
        if invalid.returncode==0 or '--verified-math requires' not in invalid.stderr:
            raise AssertionError('unsupported non-MaterialX CLI path was accepted')
    print('PASS: reference/strict graph math through both CLIs and both CPU integrators')
    return 0

if __name__=='__main__':
    raise SystemExit(main())
