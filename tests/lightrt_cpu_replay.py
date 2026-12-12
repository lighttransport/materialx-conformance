#!/usr/bin/env python3
"""Compile and run small CPU replays without modifying the source checkout."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lightrt-root', type=Path, required=True)
    parser.add_argument('--build-dir', type=Path, required=True)
    parser.add_argument('target', choices=('lean_vectors', 'bsdf_response', 'lightbsdf_response'))
    args = parser.parse_args()
    root = args.lightrt_root.resolve()
    source = root/'examples/mtlxrender'
    output = args.build_dir.resolve()/args.target
    output.parent.mkdir(parents=True, exist_ok=True)
    if args.target == 'lean_vectors':
        files = ['tests/lean_vectors.c', 'tests/texture_stub.c', 'mtlx_doc.c',
                 'mtlx_xml.c', 'mtlx_eval.c', 'color.c']
    elif args.target == 'bsdf_response':
        files = ['tests/bsdf_response.c', 'bsdf.c']
    else:
        files = ['tests/lightbsdf_response.c']
    command = ['nice', '-n', '10', *shlex.split(os.environ.get('CC', 'cc')),
               '-std=c11', '-O2', '-D_POSIX_C_SOURCE=200809L']
    for directory in [source, source/'tests', root, source/'deps',
                      source/'deps/tinyexr/include', root/'viewer/third_party']:
        command += ['-I', str(directory)]
    command += ['-o', str(output), *(str(source/file) for file in files), '-lm', '-lpthread']
    subprocess.run(command, cwd=source, check=True, timeout=180)
    subprocess.run(['nice', '-n', '10', str(output)], cwd=output.parent, check=True, timeout=180)


if __name__ == '__main__':
    main()
