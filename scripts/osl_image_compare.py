#!/usr/bin/env python3
"""Measure LightRT against MaterialX-generated OSL on a chosen environment.

The driver, oslc and testrender are supplied by the caller; no dependencies are
installed or written into the MaterialX checkout. Comparisons use the existing
LightRT camera/sphere setup and fit a single exposure in linear RGB. The output
is diagnostic: exposure fitting and finite samples cannot prove parity.
"""
import argparse
import math
import os
import re
from pathlib import Path
import shutil
import struct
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


def read_exr(reader, path):
    proc = subprocess.run([str(reader), str(path)], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=True)
    header, sep, data = proc.stdout.partition(b'\n')
    if not sep:
        raise ValueError('EXR reader did not return dimensions')
    w, h = map(int, header.split())
    if w <= 0 or h <= 0 or len(data) != w*h*3*4:
        raise ValueError('invalid EXR reader output')
    pixels = struct.unpack('=' + str(w*h*3) + 'f', data)
    if not all(math.isfinite(v) for v in pixels):
        raise ValueError(f'non-finite EXR pixels in {path}')
    return w, h, pixels


def compare_linear(reader, candidate, reference):
    w, h, c = read_exr(reader, candidate)
    wr, hr, r = read_exr(reader, reference)
    if (w, h) != (wr, hr):
        raise ValueError('reference and candidate EXR dimensions differ')
    pixels = []
    for y in range(h):
        for x in range(w):
            if (x-(w-1)/2)**2 + (y-(h-1)/2)**2 <= (0.27*min(w,h))**2:
                pixels.extend(3*(y*w+x)+k for k in range(3))
    denom = sum(c[i]*c[i] for i in pixels)
    exposure = sum(c[i]*r[i] for i in pixels)/denom if denom else 1.0
    errors = [c[i]*exposure-r[i] for i in pixels]
    rmse = math.sqrt(sum(e*e for e in errors)/len(errors))
    means = [sum(errors[k::3])/(len(errors)/3) for k in range(3)]
    return exposure, rmse, means

def compare_toggle_linear(reader, ref_off, ref_on, candidate_off, candidate_on):
    images = [read_exr(reader, path) for path in (ref_off, ref_on, candidate_off, candidate_on)]
    w, h, _ = images[0]
    if any((iw, ih) != (w, h) for iw, ih, _ in images):
        raise ValueError('toggle probe image dimensions differ')
    indices = [3*(y*w+x)+k for y in range(h) for x in range(w)
               if (x-(w-1)/2)**2 + (y-(h-1)/2)**2 <= (0.27*min(w,h))**2
               for k in range(3)]
    ref_delta = [images[1][2][i]-images[0][2][i] for i in indices]
    candidate_delta = [images[3][2][i]-images[2][2][i] for i in indices]
    rms = lambda values: math.sqrt(sum(v*v for v in values)/len(values))
    return rms(ref_delta), rms(candidate_delta), rms([a-b for a, b in zip(ref_delta, candidate_delta)])

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('driver', 'oslc', 'testrender', 'osl-include', 'lightrt-root', 'materialx-root'):
        p.add_argument('--'+name, required=True, type=Path)
    p.add_argument('--osl-ld-library-path', default='', help='library search path for the OSL tools')
    p.add_argument('--output-dir', type=Path, help='retain generated images and shaders here')
    p.add_argument('--environment', type=Path, help='HDR environment; defaults to uniform white')
    p.add_argument('--exr-reader', type=Path, help='optional compiled read_exr_float helper')
    p.add_argument('--probe-pearl-film', action='store_true',
                   help='also render pearl with film and subsurface toggled')
    p.add_argument('--probe-transmission-ior', action='store_true',
                   help='also render OpenPBR transmission at three specular weights and a rough case')
    p.add_argument('--probe-coated-transmission', action='store_true',
                   help='also render a colored, darkened coated OpenPBR glass')
    p.add_argument('--skip-examples', action='store_true',
                   help='run only explicitly requested optional probes')
    p.add_argument('--probe-fuzzed-transmission', action='store_true',
                   help='also render matched coated-glass cases with fuzz disabled and enabled')
    p.add_argument('--pixel-filter', choices=('tent', 'box'), default='tent',
                   help='LightRT pixel filter; tent matches the OSL reference (default)')
    p.add_argument('--spp', type=int, default=256, help='LightRT samples per pixel')
    p.add_argument('--lightrt-arg', action='append', default=[],
                   help='extra mtlxrender argument (repeatable), e.g. --lightrt-arg=--ms-dielectric')
    p.add_argument('--testrender-arg', action='append', default=[],
                   help='extra testrender argument (repeatable), e.g. '
                        '--testrender-arg=--bsdl-single-scatter (needs patches/osl)')
    p.add_argument('--osl-aa', type=int, default=16, help='OSL samples per pixel is this value squared')
    p.add_argument('--background-resolution', type=int, default=512,
                   help='OSL importance table width/height (default: 512)')
    p.add_argument('--max-rmse', type=float, default=None,
                   help='gate: fail when any masked sRGB RMSE exceeds this value')
    p.add_argument('--exposure-range', default=None,
                   help='gate: fail when a fitted exposure is outside LO,HI (default no gate)')
    args = p.parse_args()
    results = []
    if args.skip_examples and not (args.probe_pearl_film or args.probe_transmission_ior or
                                   args.probe_coated_transmission or args.probe_fuzzed_transmission):
        p.error('--skip-examples requires at least one probe')
    if args.probe_pearl_film and not args.exr_reader:
        p.error('--probe-pearl-film requires --exr-reader')
    if args.spp < 1 or args.osl_aa < 1:
        p.error('--spp and --osl-aa must be positive')
    if args.background_resolution < 32:
        p.error('--background-resolution must be at least 32')
    root = args.materialx_root.resolve()
    light = args.lightrt_root.resolve() / 'examples/mtlxrender'
    verify = light / 'verify'
    osl_env = os.environ.copy()
    osl_env['TESTRENDER_AA'] = str(args.osl_aa)
    if args.osl_ld_library_path:
        osl_env['LD_LIBRARY_PATH'] = args.osl_ld_library_path
    cases = ('OpenPbr/open_pbr_default', 'OpenPbr/open_pbr_carpaint',
             'OpenPbr/open_pbr_pearl', 'StandardSurface/standard_surface_glass')
    def execute(out):
        out.mkdir(parents=True, exist_ok=True)
        testrender = args.testrender.resolve()
        if args.testrender_arg:
            # MaterialX's OslRenderer (inside the driver) runs testrender itself, so pass
            # the extra flags through a wrapper executable.
            import shlex
            wrapper = out / 'testrender-wrapper.sh'
            wrapper.write_text('#!/bin/sh\nexec ' + shlex.quote(str(testrender)) + ' '
                               + ' '.join(shlex.quote(a) for a in args.testrender_arg)
                               + ' "$@"\n')
            wrapper.chmod(0o755)
            testrender = wrapper
        utils = out / 'utils'
        shutil.copytree(root / 'source/MaterialXTest/MaterialXRenderOsl/Utilities', utils,
                        dirs_exist_ok=True)
        if args.environment:
            envmap = args.environment.resolve()
            if not envmap.is_file():
                raise FileNotFoundError(envmap)
        else:
            envmap = out / 'white.hdr'
            write_white_hdr(envmap)
        template = (verify / 'osl_scene_template.xml').read_text()
        template, count = re.subn(r'(<Background\s+resolution=")[0-9]+(")',
                                  lambda m: m.group(1)+str(args.background_resolution)+m.group(2),
                                  template)
        if count != 1:
            raise ValueError('expected exactly one Background resolution in scene template')
        scene = out / 'scene_template.xml'
        scene.write_text(template)
        sphere = out / 'sphere.obj'
        run(['python3', verify / 'assets/gen_sphere.py', sphere, '128', '64'])
        materials = [] if args.skip_examples else [
            (case.split('/')[-1], root / 'resources/Materials/Examples' / (case + '.mtlx'))
            for case in cases]
        if args.probe_pearl_film:
            pearl = (root / 'resources/Materials/Examples/OpenPbr/open_pbr_pearl.mtlx').read_text()
            for subsurface in (0, 1):
                for film in (0, 1):
                    source, n1 = re.subn(r'(name="subsurface_weight" type="float" value=")[^"]+(")',
                                         lambda m: m.group(1)+str(subsurface)+m.group(2), pearl)
                    source, n2 = re.subn(r'(name="thin_film_weight" type="float" value=")[^"]+(")',
                                         lambda m: m.group(1)+str(film)+m.group(2), source)
                    if n1 != 1 or n2 != 1:
                        raise ValueError('unexpected pearl input structure')
                    name = f'pearl-ss{subsurface}-film{film}'
                    material = out / (name + '.mtlx')
                    material.write_text(source)
                    materials.append((name, material))
        if args.probe_transmission_ior:
            for weight, roughness in (('0', '0.02'), ('0.25', '0.02'),
                                      ('1', '0.02'), ('1', '0.7')):
                name = f'transmission-ior-weight-{weight}-roughness-{roughness}'
                material = out / (name + '.mtlx')
                material.write_text(
                    '<materialx version="1.39"><open_pbr_surface name="s" '
                    'type="surfaceshader"><input name="base_weight" type="float" value="0"/>'
                    f'<input name="specular_weight" type="float" value="{weight}"/>'
                    '<input name="specular_ior" type="float" value="1.6"/>'
                    f'<input name="specular_roughness" type="float" value="{roughness}"/>'
                    '<input name="transmission_weight" type="float" value="1"/>'
                    '</open_pbr_surface><surfacematerial name="m" type="material">'
                    '<input name="surfaceshader" type="surfaceshader" nodename="s"/>'
                    '</surfacematerial></materialx>')
                materials.append((name, material))
        if args.probe_coated_transmission:
            name = 'coated-transmission'
            material = out / (name + '.mtlx')
            material.write_text(
                '<materialx version="1.39"><open_pbr_surface name="s" type="surfaceshader">'
                '<input name="base_weight" type="float" value="0"/>'
                '<input name="base_color" type="color3" value="0.2,0.5,0.8"/>'
                '<input name="specular_weight" type="float" value="1"/>'
                '<input name="specular_ior" type="float" value="1.6"/>'
                '<input name="specular_roughness" type="float" value="0.7"/>'
                '<input name="transmission_weight" type="float" value="1"/>'
                '<input name="coat_weight" type="float" value="0.7"/>'
                '<input name="coat_color" type="color3" value="0.2,0.6,0.9"/>'
                '<input name="coat_ior" type="float" value="1.4"/>'
                '<input name="coat_roughness" type="float" value="0.25"/>'
                '<input name="coat_darkening" type="float" value="0.7"/>'
                '</open_pbr_surface><surfacematerial name="m" type="material">'
                '<input name="surfaceshader" type="surfaceshader" nodename="s"/>'
                '</surfacematerial></materialx>')
            materials.append((name, material))
        if args.probe_fuzzed_transmission:
            for weight, coat in (('0', '0'), ('0.8', '0'), ('0', '0.7'), ('0.8', '0.7')):
                name = f'fuzzed-transmission-fuzz-{weight}-coat-{coat}'
                material = out / (name + '.mtlx')
                material.write_text(
                    '<materialx version="1.39"><open_pbr_surface name="s" type="surfaceshader">'
                    '<input name="base_weight" type="float" value="0"/>'
                    '<input name="specular_weight" type="float" value="1"/>'
                    '<input name="specular_ior" type="float" value="1.6"/>'
                    '<input name="specular_roughness" type="float" value="0.7"/>'
                    '<input name="transmission_weight" type="float" value="1"/>'
                    f'<input name="coat_weight" type="float" value="{coat}"/>'
                    '<input name="coat_roughness" type="float" value="0.25"/>'
                    f'<input name="fuzz_weight" type="float" value="{weight}"/>'
                    '<input name="fuzz_color" type="color3" value="0.8,0.4,0.2"/>'
                    '<input name="fuzz_roughness" type="float" value="0.5"/>'
                    '</open_pbr_surface><surfacematerial name="m" type="material">'
                    '<input name="surfaceshader" type="surfaceshader" nodename="s"/>'
                    '</surfacematerial></materialx>')
                materials.append((name, material))
        for name, material in materials:
            case_dir = out / name
            case_dir.mkdir(exist_ok=True)
            ref, candidate = case_dir / 'osl.png', case_dir / 'lightrt.png'
            candidate_exr = case_dir / 'lightrt.exr'
            run([args.driver.resolve(), material, ref, envmap, '128', '128', root,
                 args.oslc.resolve(), testrender, args.osl_include.resolve(),
                 utils, scene], osl_env)
            run([light / 'mtlxrender', '--obj', sphere, '--mtlx', material,
                 '--env', envmap, '--env-intensity', '1', '--env-rotation', '180',
                 '--hide-env', '--cam-eye', '0,0,5', '--cam-target', '0,0,0',
                 '--cam-fov', '45', '--w', '128', '--h', '128', '--spp', str(args.spp),
                 '--bounces', '8', '--pixel-filter', args.pixel_filter,
                 '--out', candidate_exr, '--srgb', candidate] + list(args.lightrt_arg))
            exposure, rmse = compare(candidate, ref)
            print(f'{name}: fitted exposure={exposure:.6f}, masked sRGB RMSE={rmse:.6f}', flush=True)
            results.append((name, exposure, rmse))
            if args.exr_reader:
                scenes = list(case_dir.glob('*_scene_template.xml'))
                if len(scenes) != 1:
                    raise ValueError(f'expected one generated OSL scene in {case_dir}')
                ref_exr = case_dir / 'osl.exr'
                run([testrender, scenes[0], ref_exr, '-r', '128', '128',
                     '--path', str(utils)+os.pathsep+str(case_dir), '-aa', str(args.osl_aa)], osl_env)
                scale, linear_rmse, means = compare_linear(args.exr_reader.resolve(), candidate_exr, ref_exr)
                print(f'  linear EXR: fitted exposure={scale:.6f}, masked RMSE={linear_rmse:.6f}, '
                      f'mean RGB error=({means[0]:+.6f}, {means[1]:+.6f}, {means[2]:+.6f})', flush=True)
        if args.probe_fuzzed_transmission and args.exr_reader:
            for coat in ('0', '0.7'):
                off = out / f'fuzzed-transmission-fuzz-0-coat-{coat}'
                on = out / f'fuzzed-transmission-fuzz-0.8-coat-{coat}'
                ref_rms, candidate_rms, delta_rmse = compare_toggle_linear(
                    args.exr_reader.resolve(), off / 'osl.exr', on / 'osl.exr',
                    off / 'lightrt.exr', on / 'lightrt.exr')
                print(f'fuzz toggle coat={coat}: reference RMS={ref_rms:.6f}, '
                      f'candidate RMS={candidate_rms:.6f}, difference RMSE={delta_rmse:.6f}', flush=True)
        if args.probe_pearl_film:
            for subsurface in (0, 1):
                base = out / f'pearl-ss{subsurface}-film0'
                film = out / f'pearl-ss{subsurface}-film1'
                for label, filename in (('OSL', 'osl.exr'), ('LightRT', 'lightrt.exr')):
                    w0, h0, a = read_exr(args.exr_reader.resolve(), base / filename)
                    w1, h1, b = read_exr(args.exr_reader.resolve(), film / filename)
                    if (w0, h0) != (w1, h1):
                        raise ValueError('film probe image dimensions differ')
                    print(f'pearl subsurface={subsurface}: {label} film-toggle '
                          f'max absolute linear difference={max(abs(x-y) for x, y in zip(a, b)):.6f}', flush=True)
    if args.output_dir:
        execute(args.output_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix='mtlx-osl-comparison-') as tmp:
            execute(Path(tmp))
    failed = 0
    lo, hi = (map(float, args.exposure_range.split(','))
              if args.exposure_range else (None, None))
    for name, exposure, rmse in results:
        if args.max_rmse is not None and rmse > args.max_rmse:
            print(f'GATE FAIL: {name}: RMSE {rmse:.6f} > {args.max_rmse}')
            failed += 1
        if lo is not None and not (lo <= exposure <= hi):
            print(f'GATE FAIL: {name}: exposure {exposure:.6f} outside [{lo}, {hi}]')
            failed += 1
    if args.max_rmse is not None or lo is not None:
        print(f'OSL gate: {len(results)} cases, {failed} failures')
    raise SystemExit(1 if failed else 0)

if __name__ == '__main__':
    main()
