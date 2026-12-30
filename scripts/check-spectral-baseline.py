"""Check decoded disabled-film renders against the recorded CPU baseline."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parents[1] / "doc/validation/spectral-baseline.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("../lightrt"))
    parser.add_argument("--bin", type=Path, required=True)
    args = parser.parse_args()
    scripts = args.root.resolve() / "examples/spectral_pt/scripts"
    sys.path.insert(0, str(scripts))
    from spectral_exr import read

    expected = json.loads(BASE.read_text())
    exe = args.bin.resolve()
    with tempfile.TemporaryDirectory() as work:
        subprocess.run([sys.executable, scripts / "check_thin_film.py", "--bin", exe,
                        "--baseline", exe, "--out", work], check=True)
        files = {p.stem.removesuffix("_reference"): p
                 for p in Path(work).glob("*_reference.exr")}
        if files.keys() != expected["sha256"].keys():
            raise SystemExit("disabled-film scene set changed")
        for name, path in files.items():
            w, h, rows = read(path)
            if (w, h) != (64, 64) or any(len(row) != 80 for row in rows):
                raise SystemExit(f"{name}: spectral dimensions changed")
            digest = hashlib.sha256()
            for row in rows:
                for band in row:
                    if sys.byteorder != "little":
                        band.byteswap()
                    digest.update(band.tobytes())
            if digest.hexdigest() != expected["sha256"][name]:
                raise SystemExit(f"{name}: differs from {expected['renderer']} ({expected['platform']})")
        print(f"{len(files)} reference images match the recorded baseline")


if __name__ == "__main__":
    main()
