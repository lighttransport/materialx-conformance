"""Check EXT-006 off-mirror profiles against the all-order KC reference."""
from math import cos, radians, sin
from pathlib import Path
import runpy

oracle = Path(__file__).resolve().parents[2] / "lightusd-assets/spectral/scripts/wave_ghs.py"
profile = runpy.run_path(str(oracle))["profile"]
worst = 0.
count = 0
for f0, heights in [(.8, (27, 91, 138, 280, 808)), (.04, (5, 10, 20, 40, 80, 160))]:
    for h in heights:
        for nm in (380, 550, 780):
            for angle in (0, 45, 85, 89.9):
                a = cos(radians(angle))
                for offset in (1, 5, 20, 45):
                    b = cos(radians(angle-offset))
                    q = abs(sin(radians(angle))-sin(radians(angle-offset)))
                    x = profile(h, 1000, nm, a, b, q, f0, (.8, .9))
                    y = profile(h, 1000, nm, b, a, q, f0, (.9, .8))
                    assert 0 <= x[2] <= x[1] and x[3] >= -1e-10
                    for u, v in zip(x[1:], y[1:]):
                        worst = max(worst, abs(u-v)/max(1,abs(u),abs(v)))
                    count += 1
assert worst <= 1e-10
print(count, "profile pairs, maximum normalized reciprocity error", worst)
