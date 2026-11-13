#!/usr/bin/env python3
"""Compare every generated standard-nodedef geometry default with source XML."""
import ast
from pathlib import Path
import xml.etree.ElementTree as ET

root = Path(__file__).resolve().parents[1]
source = root / 'materialx/1.39/libraries/stdlib/stdlib_defs.mtlx'
table = root / 'tests/generated/lean/mtlx-stdlib-defs.inc'
defs = {e.get('name'): e for e in ET.parse(source).getroot().findall('nodedef')}

def active_inputs(nd, stack=()):
    name = nd.get('name')
    if name in stack:
        raise ValueError(f'cyclic nodedef inheritance: {name}')
    own = [(e.get('name'), e.get('defaultgeomprop', '')) for e in nd.findall('input')]
    parent = defs.get(nd.get('inherit'))
    if parent is None:
        return own
    names = {name for name, _ in own}
    base = active_inputs(parent, stack + (name,))
    return own + [(port, geom) for port, geom in base if port not in names]

actual = {}
current = None
for line in table.read_text().splitlines():
    if line.startswith('MTLX_STD_NODEDEF('):
        values = ast.literal_eval('(' + line[len('MTLX_STD_NODEDEF('):-1] + ')')
        current = values[0]
        if current in actual:
            raise SystemExit(f'duplicate generated nodedef: {current}')
        actual[current] = []
    elif line.startswith('MTLX_STD_INPUT('):
        if current is None:
            raise SystemExit('generated input without a nodedef')
        values = ast.literal_eval('(' + line[len('MTLX_STD_INPUT('):-1] + ')')
        if len(values) != 5:
            raise SystemExit(f'wrong input row width in {current}')
        actual[current].append((values[0], values[4]))
if set(actual) != set(defs):
    raise SystemExit('generated and source nodedef sets differ')
for name, nd in defs.items():
    expected = active_inputs(nd)
    if actual[name] != expected:
        raise SystemExit(f'input geometry defaults differ for {name}: {actual[name]} != {expected}')
count = sum(bool(geom) for rows in actual.values() for _, geom in rows)
if count < 145 or ('texcoord', 'UV0') not in actual['ND_image_float']:
    raise SystemExit(f'geometry default coverage too small: {count}')
print(f'{len(actual)} nodedefs checked; {count} active geometry-property defaults agree')

source_geom = ET.parse(source).getroot().findall('geompropdef')
expected_geom = [(e.get('name'), e.get('type'), e.get('geomprop'),
                  int('space' in e.attrib), e.get('space', ''),
                  int('index' in e.attrib), e.get('index', '')) for e in source_geom]
geom_table = root / 'tests/generated/lean/mtlx-stdlib-geomprops.inc'
actual_geom = [ast.literal_eval('(' + line[len('MTLX_STD_GEOMPROPDEF('):-1] + ')')
               for line in geom_table.read_text().splitlines()
               if line.startswith('MTLX_STD_GEOMPROPDEF(')]
if actual_geom != expected_geom or len(actual_geom) != 9:
    raise SystemExit(f'geometry definition table differs: {actual_geom} != {expected_geom}')
print(f'{len(actual_geom)} standard geometry definitions agree')
