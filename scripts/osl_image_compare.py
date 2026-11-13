#!/usr/bin/env python3
"""Measure LightRT against MaterialX-generated OSL on a white environment.

The driver, oslc and testrender are supplied by the caller; no dependencies are
installed or written into the MaterialX checkout. Comparisons use the existing
LightRT camera/sphere setup and fit a single exposure in linear RGB. The output
is diagnostic: fitting exposure and using one environment cannot prove parity.
"""
import argparse
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from materialx_view_compare import linear_srgb, read_png, write_white_hdr


def run(command, env=None):
    result = subprocess.run([str(x) for x in command], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f'command failed ({result.returncode}): {command!r}\n{result.stdout}')


def linear_to_srgb(v):
    v = max(0.0, min(1.0, v))
    return 12.92*v if v <= 0.0031308 else 1.055*v**(1/2.4)-0.055


def compare(candidate, reference):
    w, h, nc, c = read_png(candidate)
    wr, hr, nr, r = read_png(reference)
    if (w, h) != (wr, hr):
        raise ValueError('reference and candidate dimensions differ')
    pixels = []
    for y in range(h):
        for x in range(w):
            if (x-(w-1)/2)**2 + (y-(h-1)/2)**2 > (0.27*min(w,h))**2:
                continue
            for k in range(3):
                pixels.append((linear_srgb(c[y][x*nc+k]), linear_srgb(r[y][x*nr+k])))
    denom = sum(a*a for a, _ in pixels)
    exposure = sum(a*b for a, b in pixels)/denom if denom else 1.0
    rmse = math.sqrt(sum((linear_to_srgb(a*exposure)-linear_to_srgb(b))**2
                         for a, b in pixels)/len(pixels))
    return exposure, rmse


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('driver', 'oslc', 'testrender', 'osl-include', 'lightrt-root', 'materialx-root'):
        p.add_argument('--'+name, required=True, type=Path)
    p.add_argument('--osl-ld-library-path', default='', help='library search path for the OSL tools')
    p.add_argument('--output-dir', type=Path, help='retain generated images and shaders here')
    args = p.parse_args()
    root = args.materialx_root.resolve()
    light = args.lightrt_root.resolve() / 'examples/mtlxrender'
    verify = light / 'verify'
    osl_env = os.environ.copy()
    if args.osl_ld_library_path:
        osl_env['LD_LIBRARY_PATH'] = args.osl_ld_library_path
    cases = ('OpenPbr/open_pbr_default', 'OpenPbr/open_pbr_carpaint',
             'OpenPbr/open_pbr_pearl', 'StandardSurface/standard_surface_glass')
    def execute(out):
        out.mkdir(parents=True, exist_ok=True)
        utils = out / 'utils'
        shutil.copytree(root / 'source/MaterialXTest/MaterialXRenderOsl/Utilities', utils,
                        dirs_exist_ok=True)
        white = out / 'white.hdr'
        write_white_hdr(white)
        sphere = out / 'sphere.obj'
        run(['python3', verify / 'assets/gen_sphere.py', sphere, '128', '64'])
        for case in cases:
            name = case.split('/')[-1]
            material = root / 'resources/Materials/Examples' / (case + '.mtlx')
            ref, candidate = out / (name+'-osl.png'), out / (name+'-lightrt.png')
            run([args.driver.resolve(), material, ref, white, '128', '128', root,
                 args.oslc.resolve(), args.testrender.resolve(), args.osl_include.resolve(),
                 utils, verify / 'osl_scene_template.xml'], osl_env)
            run([light / 'mtlxrender', '--obj', sphere, '--mtlx', material,
                 '--env', white, '--env-intensity', '1', '--env-rotation', '180',
                 '--hide-env', '--cam-eye', '0,0,5', '--cam-target', '0,0,0',
                 '--cam-fov', '45', '--w', '128', '--h', '128', '--spp', '256',
                 '--bounces', '8', '--out', out/(name+'-lightrt.exr'), '--srgb', candidate])
            exposure, rmse = compare(candidate, ref)
            print(f'{name}: fitted exposure={exposure:.6f}, masked sRGB RMSE={rmse:.6f}', flush=True)
    if args.output_dir:
        execute(args.output_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix='mtlx-osl-comparison-') as tmp:
            execute(Path(tmp))

if __name__ == '__main__':
    main()
