#!/usr/bin/env python3
"""Check an exported physical-expression witness and reject a forged operand."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, required=True)
    parser.add_argument("--lake", required=True)
    args = parser.parse_args()
    lean = args.lean_dir.resolve()
    generator = lean/".lake/build/bin/mtlxspec-albedo-range-witness"
    with tempfile.TemporaryDirectory(prefix="albedo-range-witness-") as directory:
        good = Path(directory)/"Accepted.lean"
        for indexed in (False, True):
            check_candidate(args, lean, generator, good, indexed)
        program = Path(directory)/"Program.lean"
        generated = subprocess.run([str(lean/".lake/build/bin/mtlxspec-albedo-range-program"), str(program)],
                                   cwd=lean, text=True, capture_output=True, timeout=60)
        assert generated.returncode == 0, generated.stdout+generated.stderr
        assert program.read_bytes() == (lean/"MtlxSpec/AlbedoRangeProgram.lean").read_bytes(), "indexed program drift"
    print("both joint-response checkers accepted; forged operands rejected; indexed program reproduced")


def check_candidate(args, lean, generator, good, indexed):
    generated = subprocess.run([str(generator), str(good), "joint", *(["indexed"] if indexed else [])], cwd=lean,
                               text=True, capture_output=True, timeout=60)
    assert generated.returncode == 0, generated.stdout+generated.stderr
    result = subprocess.run([args.lake, "env", "lean", str(good)], cwd=lean,
                            text=True, capture_output=True, timeout=180)
    assert result.returncode == 0, result.stdout+result.stderr
    lines = good.read_text().splitlines()
    first = next(i for i, line in enumerate(lines) if line.startswith("  (") and "⟨" in line)
    reference = lines[first].split(",")[0]
    lines[first] = reference+", ⟨(1000:Rat),(1001:Rat)⟩),"
    bad = good.parent/"Forged.lean"
    bad.write_text("\n".join(lines)+"\n")
    rejected = subprocess.run([args.lake, "env", "lean", str(bad)], cwd=lean,
                              text=True, capture_output=True, timeout=180)
    assert rejected.returncode != 0, "forged operand interval was accepted"
    assert "decide" in rejected.stdout+rejected.stderr, rejected.stdout+rejected.stderr
    assert "unexpected token" not in rejected.stdout+rejected.stderr, rejected.stdout+rejected.stderr


if __name__ == "__main__":
    main()
