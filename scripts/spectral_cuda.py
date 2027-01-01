"""Pin production sm_86 instructions and replay the linked renderer image."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess

# nvcc 12.4, -O2 --fmad=false. Pin the complete instructions including
# control flow outside the wavelength calculation and all downstream uses.
EXPECTED = {
    "8k_raygenE9SptKSceneP7SptPathP6SptRay":
        "4de5db456d4f608e0ebab35b0795c3924a19e09b07ef102456bf963c325464ab",
    "9k_resolveE9SptKSceneP7SptPathP6SptRayPK9SptShadowPKhPfSA_Pj":
        "7361fd4a0206ad8ed2710fbf15c5344f1e1980c02f6f277931a19e597db853fa",
    "13k_light_startE9SptKSceneP7SptPathP6SptRayP9SptShadow":
        "2169a4b60d9871009dadda8ca6bb20cf929e058bbac4af261a6b7a1e623b79be",
    "15k_light_resolveE9SptKSceneP7SptPathP6SptRayP9SptShadowPKhPfS9_Pj":
        "699696d3e56420d160fe35b96fdd1f4da6598b62933404fc13fcce2aadcbab5f",
    "12k_view_startE9SptKSceneP7SptPathP6SptRayP9SptShadow":
        "8e3cc67b5c5d7b35ebfb54a965a7cf2f3fcef5dbf04ac25a98c1bc8cb6095071",
    "12k_view_flushE9SptKScenePfS1_":
        "7be97dd742cb4b9f1fd237ffdd88a43776e88f15afeaf26419f1fee9a900e288",
}


def slices():
    path = Path(__file__).resolve().parents[1] / "tests/spectral_cuda.sass.txt"
    sections = {}
    for line in path.read_text().splitlines():
        if line.startswith("["):
            key, = [k for k in EXPECTED if line[1:-1]+"E9" in k]
            sections[key] = {}
        else:
            pc, op = line.split(" ", 1)
            sections[key][int(pc, 16)] = op
    return sections


SLICES = slices()


def kernels(binary):
    result = {}
    lines = subprocess.check_output(["cuobjdump", "--dump-sass", binary], text=True)
    for body in lines.split("Function : ")[1:]:
        symbol, _, code = body.partition("\n")
        match = re.fullmatch(r"_ZN\d+_GLOBAL__N__\w+_spt_cuda_cu_[0-9a-f]{8}(\d+k_\w+E9SptKScene\w+)", symbol.strip())
        if not match or match[1] not in EXPECTED:
            continue
        key = match[1]
        if key in result:
            raise ValueError(f"duplicate {key}")
        ops = re.findall(r"/\*([0-9a-f]+)\*/\s+([^;\n]+);", code)
        if not ops or any(int(pc, 16) != 16*i for i, (pc, _) in enumerate(ops)):
            raise ValueError(f"incomplete disassembly {key}")
        result[key] = symbol.strip(), "\n".join(" ".join(op.split()) for _, op in ops)
    return result


def verify(name, code):
    ops = code.splitlines()
    for pc, expected in SLICES[name].items():
        if pc//16 >= len(ops) or ops[pc//16] != expected:
            raise ValueError(f"{name} at {pc:04x}: expected {expected}")
    if sha256(code.encode()).hexdigest() != EXPECTED[name]:
        raise ValueError(f"unreviewed production instructions for {name}")


def check(root, work, build, execute, cc):
    src = root / "examples/spectral_pt"
    if not build:
        build = work / "gpu"
        subprocess.run(["make", "-C", src, "-j4", "CUDA=1", "VK=1", "CUDA_ARCH=sm_86",
                        f"BUILD={build}", build / "spectral_pt"], check=True)
    exe = (build / "spectral_pt").resolve()
    obj = kernels(build / "spt_cuda.o")
    linked = kernels(exe)
    if obj.keys() != EXPECTED.keys() or obj != linked:
        raise ValueError(f"missing kernels or link mismatch: {list(obj)}, {list(linked)}")
    for key, (_, code) in obj.items():
        verify(key, code)
        print(key, len(code.splitlines()), "instructions matched")
    # k_raygen: LB branch, hero source, early-wrap predicate, scale and store.
    name, = [k for k in EXPECTED if "k_raygenE9" in k]
    code = obj[name][1]
    for old, new in [("BRA 0x680", "BRA 0x670"), ("R0.reuse, 0.333", "R1.reuse, 0.333"),
                     ("@!P2 FRND", "@P2 FRND"), ("R13, 400", "R13, 401"),
                     ("[R14.64+0x14], R11", "[R14.64+0x18], R11")]:
        if old not in code:
            raise ValueError(old)
        try:
            verify(name, code.replace(old, new, 1))
        except ValueError:
            continue
        raise ValueError(f"accepted mutation {new}")
    if not execute:
        return
    subprocess.run(["cuobjdump", "-xelf", "all", exe], cwd=work, check=True)
    image, = [p for p in work.glob("*.sm_86.cubin") if kernels(p) == linked]
    test = Path(__file__).resolve().parents[1] / "tests/spectral_cuda.c"
    subprocess.run([cc, "-O2", "-ffp-contract=off", "-I"+str(src), "-I"+str(root),
                    "-I"+str(src.parent/"mtlxrender/deps/tinyvdb"), test, "-lcuda", "-lm",
                    "-o", work/"replay"], check=True)
    subprocess.run([work/"replay", image, *(linked[k][0] for k in EXPECTED)], check=True)
