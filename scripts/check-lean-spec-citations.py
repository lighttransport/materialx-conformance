#!/usr/bin/env python3
"""Mechanical citation audit for the Lean model and the SPEC-ISSUE registry.

Registry rows (verif/lean/ISSUES.md): the `spec` cell names a vendored document
and line range, e.g. `Specification L126-130`; every reference must lie inside
that document and every quoted fragment (>= 12 characters) in the claim column
must occur (after whitespace/quote/markup normalization) within the cited
lines widened by SLACK lines.

Lean sources (verif/lean/MtlxSpec/**): every `CLAIM: "..." (L<n>[-<m>])` is
checked the same way against the document named by the nearest preceding
`SPEC: <file> L...` line.

This checks that citations point at the quoted text; it does not judge
whether the claim built on the text is correct.
"""
import argparse
import html
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC_DIR = ROOT / 'materialx/1.39/spec'
ISSUES = ROOT / 'verif/lean/ISSUES.md'
# The hair formalization is a standalone Lean library that reuses MtlxSpec;
# include it so its SPEC/CLAIM comments get the same mechanical audit.
SOURCES = (ROOT / 'verif/lean/MtlxSpec', ROOT / 'verif/lean/HairSpec')
DOCS = {'Specification': 'MaterialX.Specification.md', 'StandardNodes': 'MaterialX.StandardNodes.md',
        'PBRSpec': 'MaterialX.PBRSpec.md', 'GeomExts': 'MaterialX.GeomExts.md',
        'Supplement': 'MaterialX.Supplement.md'}
SLACK = 3
REF = re.compile(r'L(\d+)(?:-(\d+))?')
DOCREF = re.compile(r'(Specification|StandardNodes|PBRSpec|GeomExts|Supplement)((?:[ ,]+L\d+(?:-\d+)?)+)')
QUOTE = re.compile(r'[“"]([^”"]{12,}?)[”"]')


def norm(text):
    text = html.unescape(text)
    text = text.replace('“', '"').replace('”', '"').replace('’', "'").replace('‘', "'")
    text = re.sub(r'\[([^\]]*)\]\([^)]*\)', r'\1', text)
    text = re.sub(r'</?em>', '', text)
    text = re.sub(r'[`*_\\|"]', ' ', text)
    text = re.sub(r'\s+', ' ', text)
    return text.strip().lower()


def spans(text):
    return [(int(m.group(1)), int(m.group(2) or m.group(1))) for m in REF.finditer(text)]


def window(lines, sp):
    return norm(' '.join(' '.join(lines[max(lo - 1 - SLACK, 0):min(hi + SLACK, len(lines))])
                         for lo, hi in sp))


def fragments(quote):
    return [f for f in re.split(r'…|\.\.\.', quote) if len(f.strip()) >= 8]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-unverified', type=int, default=None)
    args = ap.parse_args()
    docs = {k: (SPEC_DIR / v).read_text().split('\n') for k, v in DOCS.items()}
    by_file = {v: k for k, v in DOCS.items()}
    problems, unverified, rows, quotes = [], [], 0, 0

    for raw in ISSUES.read_text().split('\n'):
        if not raw.startswith('| LEAN-'):
            continue
        cells = [c.strip() for c in raw.split('|')]
        ident, spec_cell, claim = cells[1], cells[3], cells[4]
        rows += 1
        refs = DOCREF.findall(spec_cell)
        if not refs:
            problems.append(f'{ident}: no document/line citation')
            continue
        hay = ''
        for doc, tail in refs:
            lines = docs[doc]
            for lo, hi in spans(tail):
                if lo < 1 or hi > len(lines) or hi < lo:
                    problems.append(f'{ident}: {doc} L{lo}-{hi} outside document ({len(lines)} lines)')
            hay += ' ' + window(lines, spans(tail))
        for q in QUOTE.findall(claim):
            for frag in fragments(q):
                quotes += 1
                if norm(frag) not in hay:
                    unverified.append(f'{ident}: quote not within cited lines: {frag.strip()[:70]!r}')

    token = re.compile(r'SPEC:\s*(MaterialX\.\w+\.md)|CLAIM:\s*[“"]([^”"]+)[”"]\s*\((L\d+(?:-\d+)?)\)')
    for source in SOURCES:
      for path in sorted(source.rglob('*.lean')):
        text = re.sub(r'\s*\n\s*', ' ', path.read_text())
        current = None
        for m in token.finditer(text):
            if m.group(1):
                current = by_file.get(m.group(1))
                if current is None:
                    problems.append(f'{path.relative_to(ROOT)}: unknown document {m.group(1)}')
                continue
            if current is None:
                problems.append(f'{path.relative_to(ROOT)}: CLAIM before any SPEC line')
                continue
            lines = docs[current]
            sp = spans(m.group(3))
            for lo, hi in sp:
                if lo < 1 or hi > len(lines) or hi < lo:
                    problems.append(f'{path.relative_to(ROOT)}: {m.group(3)} outside {current}')
            hay = window(lines, sp)
            for frag in fragments(m.group(2)):
                quotes += 1
                if norm(frag) not in hay:
                    unverified.append(f'{path.relative_to(ROOT)}: CLAIM not within {current} '
                                      f'{m.group(3)}: {frag.strip()[:70]!r}')

    print(f'spec citations: {rows} registry rows, {quotes} quote fragments checked, '
          f'{len(problems)} bad citations, {len(unverified)} unverified fragments')
    for line in problems + unverified:
        print('  ' + line)
    if problems or (args.max_unverified is not None and len(unverified) > args.max_unverified):
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
