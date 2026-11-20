#!/usr/bin/env python3
"""Verify that the real audit rejects three executable substitution attributes."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

PROBES = '''
namespace MtlxSpec.AuditRuntimeProbe
def alternative (n : Nat) : Nat := n+1
@[implemented_by alternative] def identity (n : Nat) : Nat := n
theorem identity_spec (n : Nat) : identity n = n := by rfl
@[extern "mtlx_audit_unused_probe"] def externalIdentity (n : Nat) : Nat := n
theorem external_spec (n : Nat) : externalIdentity n = n := by rfl
def left (n : Nat) : Nat := n
def right (n : Nat) : Nat := n+0
@[csimp] theorem replace : @left = @right := by rfl
end MtlxSpec.AuditRuntimeProbe
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-dir', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    args = parser.parse_args()
    lean = args.lean_dir.resolve()
    source = (lean/'Audit/Axioms.lean').read_text()
    location = '  let sourceRoot := (auditFile.parent.getD ".").parent.getD "."'
    assert source.count(location) == 1
    # Only relocate source discovery and add probes; keep the audit body intact.
    source = source.replace(location, '  let sourceRoot : System.FilePath := '+json.dumps(str(lean), ensure_ascii=False))
    call = '\naudit_mtlxspec_axioms\n'
    assert source.count(call) == 1
    source = source.replace(call, PROBES+call)
    with tempfile.TemporaryDirectory(prefix='lean-runtime-audit-') as directory:
        probe = Path(directory)/'Probe.lean'
        probe.write_text(source)
        result = subprocess.run(['nice', '-n', '10', args.lake, 'env', 'lean', str(probe)],
                                cwd=lean, text=True, capture_output=True, timeout=180)
        output = result.stdout+result.stderr
        assert result.returncode != 0, 'runtime substitution probes escaped the audit'
        for attribute in ('implemented_by', 'extern', 'csimp'):
            assert 'project proof dependency has '+attribute+':' in output, output
        assert 'unknownIdentifier' not in output and 'unexpected token' not in output, output
    print('implemented_by, extern, and csimp proof-dependency probes rejected')


if __name__ == '__main__':
    main()
