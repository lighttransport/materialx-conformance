#!/usr/bin/env python3
"""Replay confirmed document/value findings against pinned MaterialX 1.39.5."""
import argparse
import json
import pathlib
import re
import subprocess
import tempfile

OSL_ISSUES = {'LEAN-301', 'LEAN-302'}


def run_osl_node(mx, osl_install, category, node_type, inputs, workdir, convert_to=None):
    """Generate the reference genosl shader for one node, run it in testshade, return out."""
    import MaterialX.PyMaterialXGenShader as gs
    import MaterialX.PyMaterialXGenOsl as go
    root = pathlib.Path(mx.__file__).parent
    lib = mx.createDocument()
    mx.loadLibraries(['libraries'], mx.FileSearchPath(str(root)), lib)
    doc = mx.createDocument()
    doc.importLibrary(lib)
    node = doc.addNode(category, 'n', node_type)
    for name, value in inputs.items():
        node.setInputValue(name, value)
    if convert_to:
        # testshade cannot write struct outputs (color4); read the node through `convert`.
        outer = doc.addNode('convert', 'c', convert_to)
        outer.addInput('in', node_type).setConnectedNode(node)
        node = outer
    gen = go.OslShaderGenerator.create()
    ctx = gs.GenContext(gen)
    ctx.registerSourceCodeSearchPath(mx.FileSearchPath(str(root)))
    shader = gen.generate('t', node, ctx)
    work = pathlib.Path(workdir)
    (work / 't.osl').write_text(shader.getSourceCode(gs.PIXEL_STAGE))
    include = root / 'libraries/stdlib/genosl/include'
    subprocess.run([str(osl_install / 'bin/oslc'), '-q', '-I' + str(osl_install / 'share/OSL/shaders'),
                    '-I' + str(include), 't.osl'], cwd=work, check=True)
    text = subprocess.run([str(osl_install / 'bin/testshade'), '-g', '1', '1', '-o', 'out', 'out.exr',
                           '--print', 't'],
                          cwd=work, check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True).stdout
    values = re.findall(r'^\s*out\s*:\s*(.+)$', text, re.MULTILINE)
    assert values, text
    return [float(v) for v in values[-1].split()]


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument('--output', type=pathlib.Path)
    parser.add_argument('--osl-install', type=pathlib.Path,
                        help='OSL prefix (oslc, testshade): replays LEAN-301/302 through genosl')
    args = parser.parse_args()
    import MaterialX as mx
    assert mx.getVersionString() == '1.39.5', mx.getVersionString()
    evidence = {}

    def check(issue, observed, expected):
        assert observed == expected, (issue, observed, expected)
        evidence[issue] = observed

    check('LEAN-001', [mx.createValueFromStrings(s, t) for s, t in
          [('1.0abc', 'float'), ('0x10', 'integer'), ('1.7', 'integer')]], [1.0, 0, 1])
    check('LEAN-002', [[mx.createValueFromStrings(s, 'color3')[i] for i in range(3)]
          for s in ['1 2 3', '1,,2,3', '1,2,3,']], [[1, 2, 3]] * 3)
    check('LEAN-003', [mx.isValidName(s) for s in ['1abc', '', 'a:b']], [True] * 3)
    check('LEAN-005', mx.createValueFromStrings(r'a\,b, c', 'stringarray'), ['a\\', 'b', 'c'])
    opts = mx.XmlReadOptions()
    opts.upgradeVersion = False
    doc = mx.createDocument()
    mx.readFromXmlString(doc, '<materialx version="1.39"><nodegraph name="g">'
                         '<input name="x" type="float" value="1"/>'
                         '<input name="x" type="float" value="2"/>'
                         '</nodegraph></materialx>', mx.FileSearchPath(), opts)
    check('LEAN-006', doc.getNodeGraph('g').getInput('x').getValue(), 1.0)
    with tempfile.TemporaryDirectory() as directory:
        root = pathlib.Path(directory)
        (root / 'included.mtlx').write_text('<materialx version="1.39"><constant name="x" '
            'type="float"><input name="value" type="float" value="2"/></constant></materialx>')
        (root / 'main.mtlx').write_text('<materialx version="1.39" xmlns:xi="http://www.w3.org/2001/XInclude">'
            '<constant name="x" type="float"><input name="value" type="float" value="1"/></constant>'
            '<xi:include href="included.mtlx"/></materialx>')
        doc = mx.createDocument()
        mx.readFromXmlFile(doc, str(root / 'main.mtlx'), mx.FileSearchPath(directory), opts)
        check('LEAN-007', doc.getNode('x').getInput('value').getValue(), 2.0)
    doc = mx.createDocument()
    doc.addChildOfCategory('token', 'asset').setAttribute('value', 'document')
    graph = doc.addNodeGraph('g')
    graph.addToken('asset').setValueString('graph')
    node = graph.addNode('image', 'tex', 'color3')
    file = node.addInput('file', 'filename')
    file.setValueString('[asset]/x.exr')
    resolutions = [file.getResolvedValueString()]
    node.addToken('asset').setValueString('node')
    resolutions.append(file.getResolvedValueString())
    node.removeChild('asset')
    graph.removeChild('asset')
    resolutions.append(file.getResolvedValueString())
    check('LEAN-008', resolutions, ['graph/x.exr', 'node/x.exr', 'document/x.exr'])
    selected = []
    for types in [('color3', 'float'), ('float', 'color3')]:
        doc = mx.createDocument()
        for index, second in enumerate(types):
            nd = doc.addNodeDef('ND_' + str(index), 'color3', 'multiply')
            nd.addInput('in1', 'color3')
            nd.addInput('in2', second)
        node = doc.addNode('multiply', 'm', 'color3')
        selected.append(node.getNodeDef().getName())
    check('LEAN-101', selected, ['ND_0', 'ND_0'])
    doc = mx.createDocument()
    nd = doc.addNodeDef('ND_versioned', 'color3', 'versioned')
    nd.setVersionString('2.0')
    node = doc.addNode('versioned', 'v', 'color3')
    node.setVersionString('2')
    unmatched = node.getNodeDef() is None
    node.setVersionString('2.0')
    check('LEAN-103', [unmatched, node.getNodeDef().getName()], [True, 'ND_versioned'])
    doc = mx.createDocument()
    mx.readFromXmlString(doc, '<materialx version="1.39"><nodedef name="ND_empty" '
                         'node="empty" type="color3"/></materialx>', mx.FileSearchPath(), opts)
    nd = doc.getNodeDef('ND_empty')
    check('LEAN-104', [nd.getType(), len(nd.getOutputs())], ['color3', 0])
    if args.osl_install:
        with tempfile.TemporaryDirectory() as work:
            # LEAN-301: at F = 0 (burn) and F = 1 (dodge) the reference returns 0 and ignores
            # `mix`; mixing the operator's 0 with bg would give mix*0 + (1-mix)*bg = 0.25.
            check('LEAN-301', [run_osl_node(mx, args.osl_install, c, 'float',
                                            {'fg': f, 'bg': 0.5, 'mix': 0.5}, work)
                               for c, f in [('burn', 0.0), ('dodge', 1.0)]], [[0.0], [0.0]])
            # LEAN-302: alpha = 0 must pass `in` through (0.2, 0.4, 0.6); the reference divides
            # by alpha, which OSL defines as 0 (GLSL gives inf/NaN), so the colour is lost.
            out = run_osl_node(mx, args.osl_install, 'unpremult', 'color4',
                               {'in': mx.Color4(0.2, 0.4, 0.6, 0.0)}, work, 'color3')
            check('LEAN-302', out, [0.0, 0.0, 0.0])
    registry = pathlib.Path(__file__).resolve().parents[1] / 'verif/lean/ISSUES.md'
    confirmed = set(re.findall(r'^\| (LEAN-\d+) \|.*\| confirmed \|$', registry.read_text(), re.MULTILINE))
    if not args.osl_install:
        confirmed -= OSL_ISSUES
        print('note: --osl-install not given; LEAN-301/302 not replayed')
    assert set(evidence) == confirmed, ('confirmed registry/replay coverage drift', confirmed, set(evidence))
    result = {'materialx_version': mx.getVersionString(), 'findings': evidence}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
