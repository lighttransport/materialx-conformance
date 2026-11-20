#!/usr/bin/env python3
"""CPU smoke checks of optional witness export; numerical bounds remain untrusted."""
import importlib.util
from pathlib import Path
import sys

try:
    import numpy
except ImportError:
    sys.exit(77)

root=Path(__file__).parents[1]
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module

cert=load('certifier',root/'scripts/certify-albedo.py')
check=load('witness',root/'scripts/check-albedo-witness.py')
for param in ('vndf','cap'):
    witness={}
    lo,hi,n=cert.certify_cell((.5,.5),(.5,.5),(1.5,1.5),0,128,n0=4,param=param,witness=witness)
    reference=cert.ref_albedo(.5,.5,1.5,128)
    assert lo<=reference<=hi,(param,lo,reference,hi)
    count=check.check_witness(witness)
    assert count>16, 'smoke must exercise refinement'
    assert len(check.partition_tokens(witness['tree']))>count
    print(f'{param}: {count} leaves, exact accounting, quadrature inside numerical enclosure')
try:
    cert.certify_cell((.5,.5),(.5,.5),(1.5,1.5),0,128,n0=3)
except ValueError:
    pass
else:
    raise AssertionError('non-dyadic integration grid accepted')
