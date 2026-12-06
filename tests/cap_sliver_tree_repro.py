#!/usr/bin/env python3
"""Check that the committed cap-sliver tree is what the generator produces.

The generator is untrusted, but reproducibility of the committed partition is a
useful drift gate: a changed split heuristic must be committed explicitly rather
than silently invalidating the certificate's provenance. The kernel replay in
`cap_sliver_kernel` remains the actual soundness check.
"""
import argparse
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-dir', type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean_dir.resolve()
    exe = lean / '.lake/build/bin/mtlxspec-cap-sliver-second-tree'
    committed = lean / 'certificates/cap-sliver/tree-depth24.txt'
    assert exe.is_file(), f'missing generator: {exe}'
    assert committed.is_file(), f'missing committed tree: {committed}'

    result = subprocess.run([str(exe), '24'], cwd=lean, text=True,
                            capture_output=True, timeout=900)
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout == committed.read_text(), 'committed tree differs from generator output'
    assert 'leaves 796 unresolved 0' in result.stderr, result.stderr
    print('cap-sliver tree reproduction: 796 leaves, unresolved 0, byte-identical')


if __name__ == '__main__':
    main()
