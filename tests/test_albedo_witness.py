#!/usr/bin/env python3
import copy
import os
import subprocess
import tempfile
import importlib.util
from pathlib import Path
import unittest

path=Path(__file__).parents[1]/'scripts/check-albedo-witness.py'
spec=importlib.util.spec_from_file_location('witness_check',path)
checker=importlib.util.module_from_spec(spec); spec.loader.exec_module(checker)

class WitnessTest(unittest.TestCase):
    def setUp(self):
        leaf={'range':['0x0p+0','0x1p+0']}
        self.doc=dict(version=2,kind='untrusted-albedo-partition-witness',parameterization='vndf',
            parameters={k:['0x0p+0','0x1p+0'] for k in ['mu','alpha','eta']},
            tree=dict(axis='u',split='0x1p-1',left=dict(leaf,domain=['0x0p+0','0x1p-1','0x0p+0','0x1p+0']),
                      right=dict(leaf,domain=['0x1p-1','0x1p+0','0x0p+0','0x1p+0'])),
            summary=['0x0p+0','0x1p+0'])
    def test_valid(self):
        self.assertEqual(checker.check_witness(self.doc),2)
    def test_topology_export_discards_bounds(self):
        self.assertEqual(checker.partition_tokens(self.doc['tree']),['U','1','2','L','L'])
    @unittest.skipUnless(os.environ.get('ALBEDO_PARTITION_READER'),'Lean reader not selected')
    def test_lean_partition_reader(self):
        exe=os.environ['ALBEDO_PARTITION_READER']
        for accepted,data in [(True,'UVP1 U 1 2 L L'),(False,'UVP1 U 1 0 L L'),
                              (False,'UVP1 U 2 1 L L'),(False,'UVP1 L L'),(False,'UVP1 X 1 2 L L')]:
            with tempfile.NamedTemporaryFile(mode='w') as f:
                f.write(data);f.flush()
                run=subprocess.run([exe,f.name],capture_output=True,text=True)
                self.assertEqual(run.returncode==0,accepted,run.stdout+run.stderr)
    def test_wrong_leaf_domain(self):
        self.doc['tree']['left']['domain']=self.doc['tree']['right']['domain']
        with self.assertRaises(ValueError): checker.check_witness(self.doc)
    def test_summary_object_rejected(self):
        self.doc['summary']={'0':'unused','1':'unused'}
        with self.assertRaises(ValueError): checker.check_witness(self.doc)
    def test_missing_child(self):
        del self.doc['tree']['left']
        with self.assertRaises(ValueError): checker.check_witness(self.doc)
    def test_outside_split(self):
        self.doc['tree']['split']='0x1p+1'
        with self.assertRaises(ValueError): checker.check_witness(self.doc)
    def test_understated_summary(self):
        self.doc['summary'][1]='0x1p-1'
        with self.assertRaises(ValueError): checker.check_witness(self.doc)
    def test_nonfinite_leaf(self):
        self.doc['tree']['left']['range'][1]='inf'
        with self.assertRaises(ValueError): checker.check_witness(self.doc)
    def test_reversed_parameter(self):
        self.doc['parameters']['eta']=['0x1p+0','0x0p+0']
        with self.assertRaises(ValueError): checker.check_witness(self.doc)

if __name__=='__main__': unittest.main()
