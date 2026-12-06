#!/usr/bin/env python3
"""Canonical resolved-document dump produced by the reference MaterialX library.

Usage: oracle_dump.py [--lib FILE]... FILE

Prints the same line-oriented form as `mtlxspec-check-corpus` (the Lean model)
and LightUSD's `lmtlxinfo`; see verif/lean/MtlxSpec/Dump.lean for the format.
Only reference-library API calls decide the content: element classification,
definition resolution (`Node.getNodeDef`), inheritance (`getActiveInputs`),
file prefixes (`getResolvedValueString`) and color spaces
(`getActiveColorSpace`).
"""
import argparse
import sys

import MaterialX as mx


def lex_value(ty, text):
    if ty in ('string', 'filename'):
        return text
    return ','.join(f.strip(' \t\n\r') for f in text.split(','))


def or_dash(elem, attr):
    return elem.getAttribute(attr) if elem.hasAttribute(attr) else '-'


def binding(port):
    ty = port.getType()
    out = ' out=' + or_dash(port, 'output')
    if port.hasAttribute('interfacename'):
        return 'iface=' + port.getAttribute('interfacename')
    if port.hasAttribute('nodename'):
        return 'node=' + port.getAttribute('nodename') + out
    if port.hasAttribute('nodegraph'):
        return 'graph=' + port.getAttribute('nodegraph') + out
    if not port.hasAttribute('value'):
        return 'none'
    if ty == 'filename':
        text = port.getResolvedValueString()
    else:
        text = lex_value(ty, port.getAttribute('value'))
    res = 'value=' + text
    if ty in ('color3', 'color4', 'filename'):
        cs = port.getActiveColorSpace()
        if cs and cs not in ('data', 'none'):
            res += ' cs=' + cs
    return res


def port_line(indent, kind, port):
    return f'{indent}{kind} {port.getName()} {port.getType()} {binding(port)}\n'


def dump_node(indent, node):
    nd = node.getNodeDef()
    out = (f'{indent}node {node.getName()} {node.getCategory()} {node.getType()} '
           f'def={nd.getName() if nd else "?"}\n')
    for i in node.getInputs():
        out += port_line(indent + '  ', 'in', i)
    return out


def dump_nodedef(nd):
    out = (f'nodedef {nd.getName()} node={nd.getNodeString()} type={nd.getType()} '
           f'version={or_dash(nd, "version")} default={1 if nd.getDefaultVersion() else 0} '
           f'inherit={or_dash(nd, "inherit")}\n')
    for i in nd.getActiveInputs():
        val = lex_value(i.getType(), i.getAttribute('value')) if i.hasAttribute('value') else '-'
        out += f'  in {i.getName()} {i.getType()} {val}\n'
    for o in nd.getOutputs():
        out += f'  out {o.getName()} {o.getType()}\n'
    return out


def dump_nodegraph(ng):
    out = f'nodegraph {ng.getName()} nodedef={or_dash(ng, "nodedef")}\n'
    for i in ng.getInputs():
        out += port_line('  ', 'in', i)
    for n in ng.getNodes():
        out += dump_node('  ', n)
    for o in ng.getOutputs():
        out += port_line('  ', 'out', o)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lib', action='append', default=[])
    ap.add_argument('--upgrade', action='store_true',
                    help='upgrade legacy documents to the current MaterialX version')
    ap.add_argument('file')
    args = ap.parse_args()
    opts = mx.XmlReadOptions()
    opts.upgradeVersion = args.upgrade
    doc = mx.createDocument()
    mx.readFromXmlFile(doc, args.file, mx.FileSearchPath(), opts)
    own = [c.getName() for c in doc.getChildren()]
    for lib in args.lib:
        libdoc = mx.createDocument()
        mx.readFromXmlFile(libdoc, lib, mx.FileSearchPath(), opts)
        doc.importLibrary(libdoc)
    out = f'doc version={or_dash(doc, "version")} colorspace={or_dash(doc, "colorspace")}\n'
    for name in own:
        c = doc.getChild(name)
        if c.isA(mx.NodeDef):
            out += dump_nodedef(c)
        elif c.isA(mx.NodeGraph):
            out += dump_nodegraph(c)
        elif c.isA(mx.Node):
            out += dump_node('', c)
    sys.stdout.write(out)
    return 0


if __name__ == '__main__':
    sys.exit(main())
