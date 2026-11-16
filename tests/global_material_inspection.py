#!/usr/bin/env python3
"""Check the diagnostic trust boundary using fresh native leaf reconstruction."""
import argparse
import contextlib
import io
from pathlib import Path
import runpy
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--oracle', required=True)
    args = parser.parse_args()
    report = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                               'scripts/vndf-inspect-report.py'))['report']
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / 'partition.uvp'
        path.write_text('UVP1 L\n')
        result = subprocess.run([args.oracle, '--inspect', str(path)],
                                text=True, capture_output=True, check=True)
        text = result.stdout
        with contextlib.redirect_stdout(io.StringIO()):
            report(text)
        # These corruptions previously could be mistaken for a smaller uncertainty.
        corruptions = [text.replace('I 1', 'I 2'),
                       text.replace('I 1 false 0 1 1 1', 'I 1 false 0 1 1 2'),
                       text.replace('false\nI', 'true\nI'),
                       text + text.splitlines()[0] + '\n',
                       '\n'.join(text.splitlines()[:-1])]
        # Total area one is insufficient: these two half-area cells overlap.
        overlapping = """L 0 1 1 2 0 1 1 1 1 2 1 2
L 1 4 3 4 0 1 1 1 1 2 1 2
E 0 1 1 2 0 1 1 1 0 1 1 1 0 1 1 2 false
E 1 4 3 4 0 1 1 1 0 1 1 1 0 1 1 2 false
I 2 false 0 1 1 1
"""
        valid_split = overlapping.replace('L 1 4 3 4', 'L 1 2 1 1').replace(
            'E 1 4 3 4', 'E 1 2 1 1')
        with contextlib.redirect_stdout(io.StringIO()):
            report(valid_split)
        corruptions.append(overlapping)
        for bad in corruptions:
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    report(bad)
            except ValueError:
                continue
            raise AssertionError('corrupt report accepted')
        invalid = ['UVP1 U 2 1 L L', 'UVP1 U 1 0 L L', 'UVP1 U 1 2 L',
                   'UVP1 L L', 'UVP1 X 1 2 L L']
        for serialized in invalid:
            path.write_text(serialized)
            result = subprocess.run([args.oracle, '--inspect', str(path)],
                                    text=True, capture_output=True)
            assert result.returncode != 0, serialized
            assert not any(line.startswith('I ') for line in result.stdout.splitlines())
    print('Fresh root and split reports checked; six corrupted reports and five invalid partitions rejected')


if __name__ == '__main__':
    main()
