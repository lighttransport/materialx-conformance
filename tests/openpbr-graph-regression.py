"""Regression checks for OpenPBR mix direction, layer order and thin-wall weights."""
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET


def check_swaps(checker, library, directory):
    for node, first, second in [
        ("subsurface_thin_walled", "fg", "bg"),
        ("fuzz_layer", "top", "base"),
        ("dielectric_reflection_tf_mix", "fg", "bg"),
        ("base_substrate", "fg", "bg"),
    ]:
        tree = ET.parse(library)
        parent = tree.find(f"nodegraph/*[@name='{node}']")
        a, b = [parent.find(f"input[@name='{name}']") for name in (first, second)]
        a.set("name", second)
        b.set("name", first)
        path = directory / "swapped.mtlx"
        tree.write(path)
        result = subprocess.run([checker, path], capture_output=True, text=True)
        if result.returncode == 0 or f"drift at {node}," not in result.stderr:
            raise SystemExit(f"Expected rejection at {node}, got {result.stderr!r}")


def check_endpoints(library, directory):
    # The official examples all set g = 0, which cannot distinguish a swapped mix.
    gen = runpy.run_path(str(Path(__file__).with_name("generate-openpbr-weights.py")))
    directory.mkdir()
    for g, expected in [(-1, ("1", "0")), (1, ("0", "1"))]:
        root = ET.Element("materialx", version="1.39")
        node = ET.SubElement(root, "open_pbr_surface", name="open_pbr_surface_surfaceshader")
        ET.SubElement(node, "input", name="geometry_thin_walled", type="boolean", value="true")
        ET.SubElement(node, "input", name="subsurface_weight", type="float", value="1")
        ET.SubElement(node, "input", name="subsurface_scatter_anisotropy", type="float", value=str(g))
        for name in gen["EXAMPLES"]:
            ET.ElementTree(root).write(directory / f"{name}.mtlx")
        for row in gen["build_vectors"](directory, library)["vectors"]:
            weights = row["weights"]
            pair = (weights["subsurface_thinwall_reflection"], weights["subsurface_thinwall_transmission"])
            if pair != expected:
                raise SystemExit(f"Wrong reflection and transmission at g={g}, got {pair}")


if __name__ == "__main__":
    checker, library = map(Path, sys.argv[1:])
    with tempfile.TemporaryDirectory() as tmp:
        check_swaps(checker, library, Path(tmp))
        check_endpoints(library, Path(tmp) / "materials")
