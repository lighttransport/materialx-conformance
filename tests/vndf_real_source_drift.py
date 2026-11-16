#!/usr/bin/env python3
"""Guard the reviewed C fragments associated with the real VNDF proofs and strict word model.

This is source provenance, not proof of C, compiler, libm, or binary32 semantics.
Any change requires reviewing the real-map correspondence and finite boundary.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

FRAGMENTS = {
    'bsdf.c': ['sample_conductor_vndf', 'conductor_reflection_pdf',
               'conductor_proposal_alpha', 'conductor_frame'],
    'vecmath.h': ['v3_make', 'v3_add', 'v3_scale', 'v3_dot', 'v3_len', 'v3_normalize'],
    'verified_vndf.c': ['finite_bits', 'positive_bits', 'finite_vec', 'nonnegative',
                        'length_bits', 'scale', 'invalid_trace', 'mtlx_vf_vndf24_trace'],
}
MACROS = ['MTLX_PI', 'MTLX_TWO_PI']

def canonical(text):
    return ' '.join(text.split())

def fragments(source):
    result = {}
    for filename, names in FRAGMENTS.items():
        text = (source / filename).read_text()
        text = re.sub(r'/\*.*?\*/|//[^\n]*', ' ', text, flags=re.S)
        for name in names:
            matches = list(re.finditer(r'(?m)^[^\n;{}]*\b' + re.escape(name) + r'\s*\([^;{}]*?\)\s*\{', text))
            if len(matches) != 1:
                raise ValueError(f'{filename}:{name}: expected one definition')
            match = matches[0]
            depth, end = 1, match.end()
            while end < len(text) and depth:
                depth += (text[end] == '{') - (text[end] == '}')
                end += 1
            if depth:
                raise ValueError(f'{filename}:{name}: unterminated definition')
            body = text[match.start():end]
            if '"' in body or "'" in body:
                raise ValueError(f'{filename}:{name}: unsupported quoted token; review extractor')
            result[f'{filename}:{name}'] = hashlib.sha256(canonical(body).encode()).hexdigest()
        if filename == 'vecmath.h':
            for name in MACROS:
                matches = re.findall(r'(?m)^\s*#\s*define\s+' + re.escape(name) + r'\s+[^\n]+', text)
                if len(matches) != 1:
                    raise ValueError(f'{filename}:{name}: expected one definition')
                result[f'{filename}:{name}'] = hashlib.sha256(canonical(matches[0]).encode()).hexdigest()
    return result

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', type=Path, action='append', required=True)
    ap.add_argument('--manifest', type=Path, default=Path(__file__).with_name('vndf-real-source.json'))
    args = ap.parse_args()
    expected = json.loads(args.manifest.read_text())['fragments']
    for source in args.source:
        actual = fragments(source)
        if actual != expected:
            changed = sorted(k for k in actual.keys() | expected.keys() if actual.get(k) != expected.get(k))
            raise SystemExit(f'VNDF real-source drift in {source}: {", ".join(changed)}; review proof correspondence')
    print(f'PASS: reviewed VNDF source fragments match ({len(args.source)} trees, {len(expected)} fragments each)')

if __name__ == '__main__':
    main()
