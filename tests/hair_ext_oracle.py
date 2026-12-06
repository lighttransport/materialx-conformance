#!/usr/bin/env python3
"""Validate the authored EXT-002 hair definition library with MaterialX 1.39.

If the reference MaterialX wheel is not on PYTHONPATH the script reports SKIP
and exits zero; the SHA-256 provenance gate still covers the file bytes.
"""
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PATH = ROOT / 'materialx/hair/1.0/hair_defs.mtlx'

EXPECTED = {
    'ND_lighttransport_certified_chiang_hair_bsdf_v1':
        {'energy_budget', 'albedo_upper', 'error_budget'},
    'ND_lighttransport_chiang_hair_m0_bsdf_v1':
        {'primary_reflection_roughness'},
    'ND_lighttransport_hair_huang_bsdf_v1':
        {'aspect_ratio', 'roughness'},
    'ND_lighttransport_certified_fast_hair_bsdf_v1':
        {'fast_kernel_table', 'energy_budget', 'albedo_upper', 'error_budget'},
}


def main():
    try:
        import MaterialX as mx
    except ImportError:
        print('hair EXT-002 MaterialX oracle: SKIP (MaterialX not on PYTHONPATH)')
        return 0
    doc = mx.createDocument()
    mx.readFromXmlFile(doc, str(PATH))
    defs = list(doc.getNodeDefs())
    names = [nd.getName() for nd in defs]
    if len(names) != len(set(names)):
        print('hair EXT-002 MaterialX oracle: FAIL (duplicate nodedef names)')
        return 1
    bad = []
    for name, required in EXPECTED.items():
        matches = [nd for nd in defs if nd.getName() == name]
        if len(matches) != 1:
            bad.append(f'{name}: found {len(matches)} definitions')
            continue
        nd = matches[0]
        ports = {i.getName() for i in nd.getInputs()} | \
                {o.getName() for o in nd.getOutputs()}
        missing = sorted(required - ports)
        if missing:
            bad.append(f'{name}: missing {missing}')
    print(f'hair EXT-002 MaterialX oracle: {len(EXPECTED) - len(bad)}/{len(EXPECTED)} nodedefs valid')
    for line in bad:
        print('  ' + line)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
