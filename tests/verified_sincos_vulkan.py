#!/usr/bin/env python3
"""Replay lightrt vk/shaders/verified_sincos.glsl on Vulkan against the CPU backend.

Defaults to the CPU Vulkan driver (lavapipe/llvmpipe) so no GPU is used; pass
--device to select another physical device by name substring (for example a
real GPU, with the operator's consent). Also checks that the generated GLSL
constants match `mtlxspec-sincos --glsl`.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

LVP = '/usr/share/vulkan/icd.d/lvp_icd.json'


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--oracle', type=Path, required=True)
    ap.add_argument('--lightrt', type=Path, required=True)
    ap.add_argument('--stride', type=int, default=65537)
    ap.add_argument('--device', default='llvmpipe')
    args = ap.parse_args()
    shaders = args.lightrt / 'vk' / 'shaders'
    source = args.lightrt / 'examples' / 'mtlxrender'
    generated = subprocess.check_output([str(args.oracle), '--glsl'])
    constants = shaders / 'verified_trig_constants.glsl'
    if not constants.exists():
        # Older LightRT checkouts (e.g. branch mtlx-conformance) predate the GLSL port.
        print(f'SKIP: {constants} not found; use a LightRT checkout with vk/shaders/verified_sincos.glsl')
        return 77
    if constants.read_bytes() != generated:
        raise SystemExit('verified_trig_constants.glsl drift: regenerate with mtlxspec-sincos --glsl')
    cc, glslc = shutil.which('cc'), shutil.which('glslc')
    if not cc or not glslc:
        return 77
    env = dict(os.environ)
    if args.device == 'llvmpipe':
        if not Path(LVP).exists():
            return 77
        env['VK_ICD_FILENAMES'] = LVP
    here = Path(__file__).parent
    with tempfile.TemporaryDirectory(prefix='verified-sincos-vk-') as tmp:
        spv, harness = Path(tmp) / 'vsc.spv', Path(tmp) / 'harness'
        subprocess.run([glslc, '--target-env=vulkan1.1', '-I', str(shaders),
                        str(here / 'verified_sincos_test.comp'), '-o', str(spv)], check=True)
        if subprocess.run([cc, '-std=c11', '-O2', '-fno-fast-math', '-frounding-math',
                           '-ffp-contract=off', '-I', str(source), str(here / 'vk_sincos_harness.c'),
                           str(source / 'verified_float.c'), str(source / 'verified_math.c'),
                           '-lvulkan', '-lm', '-o', str(harness)]).returncode:
            return 77  # no Vulkan headers/loader
        return subprocess.run([str(harness), str(spv), str(args.stride), args.device],
                              env=env).returncode


if __name__ == '__main__':
    raise SystemExit(main())
