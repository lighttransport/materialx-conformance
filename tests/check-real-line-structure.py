#!/usr/bin/env python3
"""Check that the Lean real line graph is a transcription of the XML graph.

This checks structure and the clamp defaults, not the meanings of the nodes or
correctness of the XML parser used by the Lean document evaluator.
"""
import argparse
import re
import xml.etree.ElementTree as ET
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--graph', required=True)
p.add_argument('--defs', required=True)
p.add_argument('--lean', required=True)
a = p.parse_args()

def fail(msg):
    raise SystemExit(msg)

def one(items, what):
    if len(items) != 1:
        fail(f'expected one {what}, found {len(items)}')
    return items[0]

def attribs(elem, expected):
    if elem.attrib != expected:
        fail(f'{elem.tag} attributes: expected {expected}, got {elem.attrib}')

graph = one(ET.parse(a.graph).getroot().findall("nodegraph[@name='NG_line_float']"), 'line graph')
attribs(graph, {'name': 'NG_line_float', 'nodedef': 'ND_line_float'})
defs = ET.parse(a.defs).getroot()
clamp = one(defs.findall("nodedef[@name='ND_clamp_float']"), 'clamp definition')
for name, value in [('low', '0.0'), ('high', '1.0')]:
    i = one(clamp.findall(f"input[@name='{name}']"), f'clamp {name}')
    attribs(i, {'name': name, 'type': 'float', 'value': value})

# Each category/port has the type used by this particular graph.  These checks
# prevent a type-only change in the reference data from passing the shape gate.
types = {
    'subtract': ('vector2', {'in1': 'vector2', 'in2': 'vector2'}),
    'dotproduct': ('float', {'in1': 'vector2', 'in2': 'vector2'}),
    'divide': ('float', {'in1': 'float', 'in2': 'float'}),
    'clamp': ('float', {'in': 'float'}),
    'multiply': ('vector2', {'in1': 'vector2', 'in2': 'float'}),
    'distance': ('float', {'in1': 'vector2', 'in2': 'vector2'}),
    'ifgreater': ('float', {'value1': 'float', 'value2': 'float', 'in1': 'float', 'in2': 'float'}),
}
interfaces = {'texcoord': '.val (.vec2 tc.1 tc.2)', 'center': '.val (.vec2 center.1 center.2)',
              'point1': '.val (.vec2 p1.1 p1.2)', 'point2': '.val (.vec2 p2.1 p2.2)',
              'radius': '.val (.scalar radius)'}
outputs = graph.findall('output')
out = one(outputs, 'graph output')
attribs(out, {'name': 'out', 'type': 'float', 'nodename': 'dist_comp'})
if len(out):
    fail('unexpected graph output children')
rows = []
for n in graph:
    if n.tag == 'output':
        continue
    if n.tag not in types:
        fail(f'unsupported node category {n.tag}')
    ty, ports = types[n.tag]
    attribs(n, {'name': n.get('name'), 'type': ty})
    ins = []
    if len(n) != len(ports):
        fail(f'{n.get("name")}: wrong input count')
    for i in n:
        name = i.get('name')
        if i.tag != 'input' or name not in ports or len(i):
            fail(f'{n.get("name")}: unexpected input {name}')
        source_keys = [k for k in ('nodename', 'interfacename', 'value') if k in i.attrib]
        if len(source_keys) != 1:
            fail(f'{n.get("name")}.{name}: expected exactly one source')
        key = source_keys[0]
        value = i.get(key)
        attribs(i, {'name': name, 'type': ports[name], key: value})
        if key == 'nodename':
            source = f'.node "{value}" "out"'
        elif key == 'interfacename':
            source = interfaces.get(value)
            if source is None:
                fail(f'unknown interface {value}')
        elif value in ('0', '1'):
            source = f'.val (.scalar {value})'
        else:
            fail(f'unsupported literal {value}')
        ins.append(f'("{name}",{source})')
    if len({i.get('name') for i in n}) != len(ports):
        fail(f'{n.get("name")}: duplicate input')
    rows.append(f'⟨"{n.get("name")}", "{n.tag}", [{", ".join(ins)}]⟩')
expected = '[' + ', '.join(rows) + ']'
lean = Path(a.lean).read_text()
m = re.search(r'def realLineGraph\b.*?:=\s*(\[.*?\])\s*\n\s*set_option', lean, re.S)
if not m:
    fail('could not locate realLineGraph in Lean source')
compact = lambda s: re.sub(r'\s+', '', s)
if compact(m.group(1)) != compact(expected):
    fail('realLineGraph differs from the XML structure')
print('real line graph matches reference node/port structure and clamp defaults')
