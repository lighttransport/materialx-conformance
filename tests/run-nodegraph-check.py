#!/usr/bin/env python3
"""Evaluate the reference nodegraph definitions against the node formulas.

Runs `mtlxspec-check-corpus --check-nodegraphs` on the vendored standard
library. Every nodegraph whose node category the model defines directly is
evaluated on two sets of sample inputs through the graph semantics and
by the formula. Crosshatch also gets a negative-thickness sample; scalar range and colorcorrect get
additional half-gamma and exact square-root samples. A difference is only tolerated for nodegraphs whose name
starts with a prefix in the allowlist; an allowlisted prefix that no longer
differs is an error, so the list can only shrink.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--lean', required=True)
ap.add_argument('--defs', required=True)
ap.add_argument('--ng', required=True)
ap.add_argument('--allowlist', required=True)
ap.add_argument('--min-agree', type=int, default=1)
ap.add_argument('--max-undefined', type=int, help='maximum graph-undefined cases')
ap.add_argument('--max-unmodelled', type=int, help='maximum formula-unmodelled cases')
args = ap.parse_args()
if not Path(args.lean).is_file():
    print('missing Lean checker'); sys.exit(77)
allow = [l.split('#')[0].strip() for l in Path(args.allowlist).read_text().split('\n')]
allow = [a for a in allow if a]
out = subprocess.run([args.lean, '--check-nodegraphs', args.defs, args.ng],
                     capture_output=True, text=True).stdout
differ = re.findall(r'^  differ (\S+)', out, re.M)
summary = re.search(r'nodegraph check: (\d+) agree, (\d+) differ, (\d+) graph undefined, (\d+) not modelled', out)
if not summary:
    print(out[-2000:]); sys.exit(1)
unexpected = sorted({d for d in differ if not any(d.startswith(a) for a in allow)})
stale = [a for a in allow if not any(d.startswith(a) for d in differ)]
required_cases = {(name, str(sample)) for name in
                  ('NG_range_float', 'NG_colorcorrect_color3', 'NG_colorcorrect_color4')
                  for sample in (2, 3)}
observed_cases = set(re.findall(r'^  required-agree (\S+) \(sample (\d+)\)$', out, re.M))
missing_cases = sorted(required_cases - observed_cases)
print(summary.group(0))
print(f'  allowlisted differences: {len(differ) - len([d for d in differ if d in unexpected])}')
for d in unexpected:
    print(f'  unexpected difference: {d}')
for a in stale:
    print(f'  stale allowlist prefix: {a}')
for name, sample in missing_cases:
    print(f'  required sample did not agree: {name} (sample {sample})')
ok = (not unexpected and not stale and not missing_cases and int(summary.group(1)) >= args.min_agree and
      (args.max_undefined is None or int(summary.group(3)) <= args.max_undefined) and
      (args.max_unmodelled is None or int(summary.group(4)) <= args.max_unmodelled))
sys.exit(0 if ok else 1)
