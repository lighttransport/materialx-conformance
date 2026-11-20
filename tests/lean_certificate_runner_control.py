#!/usr/bin/env python3
"""Stop a certificate runner and its child without requiring shared PID visibility."""
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def main():
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(prefix='lean-runner-control-') as directory:
        directory = Path(directory)
        marker = directory/'child.pid'
        stop = directory/'stop'
        fake = directory/'lake'
        fake.write_text('#!'+sys.executable+'\nimport subprocess,sys,time\n'
                        'from pathlib import Path\n'
                        'child=subprocess.Popen([sys.executable,"-c","import time; time.sleep(30)"])\n'
                        f'Path({str(marker)!r}).write_text(str(child.pid))\n'
                        'time.sleep(30)\n')
        fake.chmod(0o755)
        process = subprocess.Popen([sys.executable,str(root/'scripts/check-lean-certificate.py'),
                                    str(directory/'unused.lean'),'--lake',str(fake),
                                    '--stop-file',str(stop),'--timeout','15'],
                                   text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic()+10
            while not marker.exists() and time.monotonic()<deadline:
                assert process.poll() is None, process.communicate()[0]
                time.sleep(.05)
            assert marker.exists(), 'stand-in Lake child did not start'
            child_pid = int(marker.read_text())
            stop.touch()
            output = process.communicate(timeout=10)[0]
            assert process.returncode == 130 and 'owned-process stop requested' in output, output
            status = Path(f'/proc/{child_pid}/status')
            deadline = time.monotonic()+2
            while True:
                try:
                    state = status.read_text()
                except FileNotFoundError:
                    break
                if 'State:\tZ' in state:
                    break
                assert time.monotonic()<deadline, 'runner left its child running'
                time.sleep(.02)
        finally:
            if process.poll() is None:
                stop.touch()
                process.communicate(timeout=10)
    print('file-based stop terminated the owned runner group and child')


if __name__ == '__main__':
    main()
