"""Read a scene-linear EXR (via oiiotool -> PFM) into a numpy array."""
import os, subprocess, sys
import numpy as np
_PREFIX = os.environ.get("OIIO_PREFIX", "/mnt/nvme01/tmp/mtlx-osl-verif/install")
OIIO = os.environ.get("OIIOTOOL", _PREFIX + "/bin/oiiotool")
ENV = dict(os.environ, LD_LIBRARY_PATH=f"{_PREFIX}/lib:{_PREFIX}/lib64:" + os.environ.get("LD_LIBRARY_PATH", ""))
def load(path):
    pfm = path + ".pfm"
    subprocess.run([OIIO, path, "--ch", "R,G,B", "-d", "float", "-o", pfm], check=True, env=ENV,
                   capture_output=True)
    with open(pfm, "rb") as f:
        assert f.readline().strip() == b"PF"
        w, h = map(int, f.readline().split())
        scale = float(f.readline())
        data = np.frombuffer(f.read(), dtype="<f4" if scale < 0 else ">f4").reshape(h, w, 3)
    return data[::-1]
if __name__ == "__main__":
    img = load(sys.argv[1])
    h, w, _ = img.shape
    c = img[h//2-h//8:h//2+h//8, w//2-w//8:w//2+w//8].mean(axis=2)
    print(f"center mean {c.mean():.4f} max {c.max():.4f}  corner {img[2,2].mean():.4f}")
