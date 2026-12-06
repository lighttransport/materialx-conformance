#!/usr/bin/env python3
"""Kernel-check one generated certificate with bounded owned-process resources."""
import argparse
import os
from pathlib import Path
import signal
import resource
import subprocess
import tempfile
import time
import uuid


def owned_rss_kib(pid):
    pending, seen, total = [pid], set(), 0
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        proc = Path('/proc') / str(current)
        try:
            status = (proc / 'status').read_text()
            total += next((int(line.split()[1]) for line in status.splitlines()
                           if line.startswith('VmRSS:')), 0)
            # A child may be spawned by any Lake worker thread.
            for children in (proc / 'task').glob('*/children'):
                try:
                    pending.extend(map(int, children.read_text().split()))
                except FileNotFoundError:
                    pass
        except (FileNotFoundError, ProcessLookupError):
            pass
    return total


def stop_owned_group(process):
    try:
        os.killpg(process.pid, signal.SIGTERM)
        process.wait(timeout=5)
    except ProcessLookupError:
        pass
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path, nargs='?')
    parser.add_argument('--build-target', help='Build one Lean module instead of checking a standalone file')
    parser.add_argument('--lean-dir', type=Path, default=Path(__file__).resolve().parents[1] / 'verif/lean')
    parser.add_argument('--lake', default=str(Path.home() / '.elan/bin/lake'))
    parser.add_argument('--timeout', type=float, default=1200)
    parser.add_argument('--rss-limit-mib', type=int, default=18432)
    parser.add_argument('--stop-file', type=Path, help='Create this file to stop only this owned process group')
    args = parser.parse_args()
    assert args.timeout > 0 and args.rss_limit_mib > 0
    assert (args.certificate is None) != (args.build_target is None), 'provide a file or one build target'
    stop_file = args.stop_file or Path(tempfile.gettempdir()) / f'mtlx-lean-{uuid.uuid4().hex}.stop'
    assert not stop_file.exists(), f'stop request already exists: {stop_file}'
    print(f'control_stop_file={stop_file}', flush=True)
    command = [args.lake, 'build', args.build_target] if args.build_target else [
        args.lake, 'env', 'lean', str(args.certificate.resolve())]
    start, peak, last_report = time.monotonic(), 0, 0
    process = subprocess.Popen(['nice', '-n', '10', *command], cwd=args.lean_dir,
                               start_new_session=True)
    reason = None
    try:
        while process.poll() is None:
            if stop_file.exists():
                reason = 'owned-process stop requested'
                break
            current_rss = owned_rss_kib(process.pid)
            peak = max(peak, current_rss)
            elapsed = time.monotonic()-start
            if elapsed-last_report >= 30:
                print(f'elapsed_seconds={elapsed:.1f} owned_rss_mib={current_rss/1024:.1f}', flush=True)
                last_report = elapsed
            if peak > args.rss_limit_mib * 1024:
                reason = 'owned-process RSS limit exceeded'
                break
            if time.monotonic() - start > args.timeout:
                reason = 'kernel-check timeout exceeded'
                break
            time.sleep(.5)
    except KeyboardInterrupt:
        reason = 'owned-process stop requested'
    finally:
        if process.poll() is None:
            stop_owned_group(process)
        if args.stop_file is None:
            stop_file.unlink(missing_ok=True)
    print(f'kernel_check_exit={process.returncode} elapsed_seconds={time.monotonic()-start:.2f} '
          f'peak_owned_rss_mib={peak/1024:.1f} '
          f'waited_child_maxrss_mib={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024:.1f}', flush=True)
    if reason:
        print(reason, flush=True)
        if 'stop requested' in reason:
            return 130
        return 124 if 'timeout' in reason else 137
    return process.returncode if process.returncode >= 0 else 128-process.returncode


if __name__ == '__main__':
    raise SystemExit(main())
