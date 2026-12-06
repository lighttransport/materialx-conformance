#!/usr/bin/env python3
"""Regression: emitted table cells must cover full native parameter cells."""
import ast
import math
from fractions import Fraction
from pathlib import Path
import unittest

# Load only the pure helper; importing the certifier initializes numerical dependencies.
module = ast.parse((Path(__file__).parents[1]/'scripts/certify-albedo.py').read_text())
helpers = [n for n in module.body if isinstance(n, ast.FunctionDef) and n.name in ('full_cell_domain','outward_eta_domain','outward_domain','partition_witness_tree')]
ns = {'Fraction': Fraction, 'math': math}
exec(compile(ast.Module(body=helpers, type_ignores=[]), '<certifier helper>', 'exec'), ns)
full_cell_domain = ns['full_cell_domain']

class CellDomainTest(unittest.TestCase):
    def test_partition_witness_topology(self):
        leaves={p:{'range':['0x0p+0','0x1p+0']} for p in ['00','01','10','11']}
        tree=ns['partition_witness_tree'](leaves)
        self.assertEqual(tree['axis'],'u')
        self.assertEqual(float.fromhex(tree['split']),.5)
        self.assertEqual(tree['left']['axis'],'v')
        self.assertEqual(tree['right']['right'],leaves['11'])
    def test_rational_grid_endpoints_outward(self):
        for n in [3,5,7,10,64]:
            for i in range(n):
                low,high = Fraction(i,n),Fraction(i+1,n)
                lo,hi = ns['outward_domain'](low,high)
                self.assertLessEqual(Fraction(lo),low)
                self.assertGreaterEqual(Fraction(hi),high)
                if n == 64:
                    self.assertEqual(Fraction(lo),low)
                    self.assertEqual(Fraction(hi),high)
    def test_eta_endpoints_outward(self):
        for c,h in [(.1,.01),(.2,.02),(.3,.03),(1/1.5,.01),(1.5,.01),(.625,.01),(1.6,.01)]:
            lo,hi = ns['outward_eta_domain'](c,h)
            self.assertLessEqual(Fraction(lo),Fraction(c)-Fraction(h))
            self.assertGreaterEqual(Fraction(hi),Fraction(c)+Fraction(h))

    def test_partial_mu_rejected(self):
        self.assertIsNone(full_cell_domain((0,.25),(.5,.75),.1,.5))
    def test_partial_alpha_rejected(self):
        self.assertIsNone(full_cell_domain((.5,.75),(0,.25),.5,.1))
    def test_aligned_full_cell_preserved(self):
        cell = ((1/64,2/64),(1/64,2/64))
        self.assertEqual(full_cell_domain(*cell,1/64,1/64),cell)
    def test_default_grid_coverage_unchanged(self):
        count = sum(full_cell_domain((i/64,(i+1)/64),(j/64,(j+1)/64),1/64,1/64)
                    is not None for i in range(64) for j in range(64))
        self.assertEqual(count,63*63)

if __name__ == '__main__':
    unittest.main()
