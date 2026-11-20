#!/usr/bin/env python3
"""Reject malformed or understated uniform physical integral certificates."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


@unittest.skipUnless(os.environ.get("ALBEDO_UNIFORM_READER"), "ALBEDO_UNIFORM_READER is not selected")
class UniformIntegralReader(unittest.TestCase):
    def run_reader(self, accepted, topology="UVP1 L", bits=None, upper=(1, 1), bounds=False):
        bits = bits or [1056964608, 1057226752, 1056964608, 1057226752, 1069463633, 1069631407]
        with tempfile.TemporaryDirectory(prefix="albedo-uniform-") as root:
            path = Path(root)/"partition.uvp"
            path.write_text(topology)
            args = [os.environ["ALBEDO_UNIFORM_READER"]]
            if bounds:
                args += ["--bounds"]
            args += [str(path), *map(str, bits)]
            if not bounds:
                args += list(map(str, upper))
            result = subprocess.run(args, capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode == 0, accepted, result.stdout+result.stderr)
        return result

    def test_analytic_unit_bound(self):
        result = self.run_reader(True)
        self.assertIn("uniform ideal cap integral accepted", result.stdout)
        self.assertIn("remain separate obligations", result.stdout)

    def test_inspect_unit_bound(self):
        self.assertIn("B 0 1 1 1", self.run_reader(True, bounds=True).stdout)

    def test_understated_bound(self):
        self.run_reader(False, upper=(999, 1000))

    def test_invalid_bound(self):
        for upper in [(1, 0), (2, 1), (-1, 1), (1, -1)]:
            with self.subTest(upper=upper):
                self.run_reader(False, upper=upper)

    def test_bad_topology(self):
        for topology in ["L", "UVP1", "UVP1 L L", "UVP1 U 2 1 L L", "UVP1 U 1 0 L L", "UVP1 V -1 1 L L"]:
            with self.subTest(topology=topology):
                self.run_reader(False, topology=topology)

    def test_invalid_parameter_boxes(self):
        for lo, hi in [(1057226752, 1056964608), (0x7f800000, 0x7f800000),
                       (0x7fc00000, 0x7fc00000), (0, 1057226752), (-1, 1057226752),
                       (1056964608, 2**32)]:
            with self.subTest(mu=(lo, hi)):
                self.run_reader(False, bits=[lo, hi, 1056964608, 1057226752, 1069463633, 1069631407])

    def test_negative_eta(self):
        self.run_reader(False, bits=[1056964608, 1057226752, 1056964608, 1057226752, 0xbf800000, 0xbf800000])

    def test_valid_subdivision(self):
        self.run_reader(True, topology="UVP1 U 1 2 V 1 2 L L V 1 2 L L")


if __name__ == "__main__":
    unittest.main()
