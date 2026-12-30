#!/usr/bin/env python3
"""Replay isolated LightRT stack estimates against the uncontracted C oracle."""
import argparse
from fractions import Fraction
from math import ceil, factorial
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

ORACLE = Path(__file__).resolve().parents[1] / "tests/lightbsdf_film_contract.c"


def estimate(source):
    stack = source.split("float lb_stack_power(", 1)[1]
    return "\n".join(re.search(rf"float {name} = [^;]+;", stack)[0]
                     for name in ("t", "normal2", "exit2"))


def run(*args):
    subprocess.run(args, check=True)


def replay(exe, separate):
    # Evaluate LightBsdfFilmPath.decay_pieces with exact rationals.
    args = [exe, "--separate"] if separate else [exe]
    rows = subprocess.check_output(args, text=True).splitlines()
    tail = Fraction(17, factorial(16)*16)
    worst = deep = Fraction(0)
    samples = 0
    for line in rows:
        if not line.startswith("decay "):
            print(line)
            continue
        d = Fraction(2*samples+1, 64)
        observed = Fraction(float.fromhex(line.split()[1]))
        k = ceil(d/16)
        x = -d/(16*k)
        poly = sum(x**i/factorial(i) for i in range(16))
        lo = max(0, poly-tail)**(16*k)
        hi = (poly+tail)**(16*k)
        error = max(observed-lo, hi-observed)
        worst = max(worst, error)
        if d >= 88:
            deep = max(deep, error)
        samples += 1
    if samples != 4096 or worst >= Fraction(1, 5000000):
        raise ValueError(f"{samples} decay samples, error bound {float(worst)}")
    if deep >= Fraction(1, 2**126):
        raise ValueError(f"excess decay error at depth >= 88: {float(deep)}")
    print("bands: all binary32 wavelengths from 380 to 780 nm passed")
    print("roulette: four thresholds over all 16777216 draw values passed")
    print(f"{samples} decay samples, absolute error bound {float(worst):.9g}, "
          f"depth >= 88: {float(deep):.9g}")


def roulette_probe(root, cuda):
    """Compile the renderer's actual decision body with a minimal lane packet."""
    directory = root / "examples/spectral_pt"
    if cuda:
        src = (directory / "spt_kernel.h").read_text()
        start = src.index("SPT_FN int spt_roulette(")
        prefix = """#include "roulette_grid.h"
#define SPT_FN static __device__ inline
#define SPT_NLAMBDA 4
struct SptPath { float T[4]; };
"""
        call = """SptPath p = {{0.5f*t,0,0,t}};
            bool keep = spt_roulette(&p,u,0.95f);
            float lane = p.T[0];"""
    else:
        src = (directory / "vk/spt_shade.comp").read_text()
        start = src.index("bool roulette(")
        prefix = src[src.index("float rr_grid_probability("):start]
        call = """vec4 p = vec4(0.5*t,0,0,t);
            bool keep = roulette(p,u,0.95);
            float lane = p.x;"""
    function = src[start:src.index("\n}", start)+2]
    qualifier = "SPT_FN " if cuda else ""
    return prefix + function + "\n" + qualifier + """bool rouletteGrid(int first, int stride) {
    for (int k = first; k < 16777216; k += stride) {
        float u = float(k)/16777216.0f;
        for (int test = 0; test < 4; ++test) {
            float t = test == 0 ? 0.0f : test == 1 ? 3.0f/33554432.0f : test == 2 ? 0.75f : 1.0f;
            int count = test == 0 ? 0 : test == 1 ? 2 : test == 2 ? 12582912 : 15938355;
            """ + call + """
            if (keep != (k < count)) return false;
            if (keep) {
                float want = test == 1 ? 0.375f : test == 3 ? 0.5263157894736842f : 0.5f;
                if (!(lane >= want-1e-7f && lane <= want+1e-7f)) return false;
            }
        }
    }
    return true;
}
"""


def band_probe(root, cuda):
    """Check both production index expressions on the whole [380,780] float grid."""
    directory = root / "examples/spectral_pt"
    files = (("spt_kernel.h", "spt_light.h") if cuda else
             ("vk/spt_shade.comp", "vk/spt_light.glsl"))
    def index_expr(name):
        src = (directory / name).read_text()
        expression = re.search(r"int b = (lam\[j\][^;]+);", src)[1]
        return (expression.replace("lam[j]", "nm").replace("SPT_", "")
                .replace("LAMBDA0", "380.0f").replace("LAMBDA1", "780.0f")
                .replace("NBANDS", "80"))
    qualifier = "SPT_FN " if cuda else ""
    convert = "__uint_as_float" if cuda else "uintBitsToFloat"
    return qualifier + """bool bandGrid(int first, int stride) {
    for (int i = first; i <= 0x44430000 - 0x43be0000; i += stride) {
        float nm = """ + convert + """(0x43be0000u + uint(i));
        int camera = """ + index_expr(files[0]) + """;
        int light = """ + index_expr(files[1]) + """;
        if (camera != light || camera < 0 || camera >= 80) return false;
        float lo = 380.0f + 5.0f*float(camera);
        if (nm < lo || (nm >= lo+5.0f && !(camera == 79 && nm == 780.0f))) return false;
    }
    return true;
}
"""


def cuda(root, work, arch):
    header = root / "examples/mtlxrender/lightbsdf.h"
    source = work / "probe.cu"
    source.write_text(roulette_probe(root, True) + band_probe(root, True) + '''
#define LB_FN static __device__ inline
#include "lightbsdf.h"
__global__ void probe(float4 *data) {
    int j = blockIdx.x*blockDim.x+threadIdx.x;
    float n0 = data[j].x, n = data[j].y, c = data[j].z;
''' + estimate(header.read_text()) + '''
    data[j].w = exit2;
}
__global__ void terminal(float4 *data) {
    int j = blockIdx.x*blockDim.x+threadIdx.x;
    float n0 = data[j].x, n = data[j].y, c = data[j].z, exit2 = data[j].w;
    LbStack layers = {};
    float power = lb_stack_power(layers,0,n0,n,0,c,600);
    float tiny = lb_stack_power(layers,0,n0,n0,0,7.88860905221e-31f,600);
    if (j%8 == 2) tiny = lb_wave_mod(3.0f*n0*8.077935669463161e-28f,4.0f*n0*8.077935669463161e-28f);
    if (j%8 == 4) {
        float t0 = n0*5.421010862427522e-20f;
        tiny = t0*t0;
    }
    if (j%8 == 6) tiny = sqrtf(n0*3.009265538105056e-36f);
    if (j%16 == 8) {
        float t = n0*0x1p-65f;
        tiny = t*t+0x1p-125f;
    }
    if (j%32 == 16) {
        LbStack pair = {{1,2},{150,75}};
        tiny = lb_stack_power(pair,(j/32)%2,1,1,0,1,600);
    }
    if (!bandGrid(j,blockDim.x*gridDim.x)) power = -2.0f;
    if (!rouletteGrid(j,blockDim.x*gridDim.x)) power = -1.0f;
    data[j] = make_float4(exit2,lb_critical_q2(n0,n,c,exit2),power,j%2 == 0 ? tiny : expf(-float(j%8192)/64.0f));
}
extern "C" int dispatch(const float in[][4], float out[][4], int rows) {
    float4 *data;
    size_t bytes = rows*sizeof(float4);
    if (rows%128 || cudaMalloc(&data,bytes) != cudaSuccess) return 0;
    if (cudaMemcpy(data,in,bytes,cudaMemcpyHostToDevice) != cudaSuccess) return 0;
    probe<<<rows/128,128>>>(data);
    terminal<<<rows/128,128>>>(data);
    int ok = cudaMemcpy(out,data,bytes,cudaMemcpyDeviceToHost) == cudaSuccess;
    cudaFree(data);
    return ok;
}
''')
    for fuse in ("false", "true"):
        exe = work / "cuda"
        run("nvcc", "-O2", "-arch="+arch, "--fmad="+fuse, "-I"+str(header.parent),
            source, work / "oracle.o", "-o", exe)
        sass = subprocess.check_output(["cuobjdump", "--dump-sass", exe], text=True)
        sass = next(block for block in sass.split("Function : ") if block.startswith("_Z5probe"))
        print("CUDA --fmad="+fuse, "FFMA instructions", sass.count("FFMA"), flush=True)
        if fuse == "false" and "FFMA" in sass:
            raise RuntimeError("unexpected FFMA in uncontracted CUDA probe")
        replay(exe, fuse == "false")


def vulkan(root, work, cc):
    # Use the same descriptor layout and dispatch helper as LightRT's Vulkan test.
    test = (root / "tests/test_lightbsdf_vk.c").read_text()
    helper = test[test.index("static int run("):]
    helper = helper[:helper.index("\n}")+2]
    host = work / "vk.c"
    host.write_text('''
#include "lightrt_c_vk.c"
#include "probe.h"
#define STRIDE 4
''' + helper + '''
int dispatch(const float in[][4], float out[][4], int rows) {
    lrt_vk_engine_options opt = {0};
    opt.device_index = -1;
    opt.prefer_discrete = 1;
    lrt_result err = LRT_RESULT_OK;
    lrt_vk_engine *e = lrt_vk_engine_create(&opt,&err);
    if (!e) return 0;
    printf("device: %s\\n",lrt_vk_engine_device_name(e));
    int ok = run(e,0,&in[0][0],&out[0][0],rows,0);
    lrt_vk_engine_destroy(e);
    return ok;
}
''')
    src = (root / "vk/shaders/lightbsdf.glsl").read_text()
    def function(name):
        start = src.index(name + "(")
        return src[start:src.index("\n}", start)+2]
    critical = "\n".join(
        [line for line in src.splitlines() if line.startswith(
            ("#define LB_PI ", "#define LB_EMPTY_STACK ", "struct LbStack ", "float lb_clamp01("))] +
        [function("void lb_sincos_turn"), function("float lb_critical_q2"), function("float lb_wave_mod"), function("float lb_stack_power")])
    shader = work / "probe.comp"
    for precise in (False, True):
        expr = estimate(src)
        production = critical
        if precise:
            production = critical.replace("float exit2 =", "precise float exit2 =")
            expr = expr.replace("float exit2", "precise float exit2")
        shader.write_text("#version 460\n" + roulette_probe(root, False) + band_probe(root, False) + production + '''
layout(local_size_x=64) in;
layout(binding=0,std430) readonly buffer In { vec4 inputs[]; };
layout(binding=1,std430) writeonly buffer Out { vec4 results[]; };
layout(push_constant) uniform Push { uint mode, count, samples, seed; } pc;
void main() {
    uint j = gl_GlobalInvocationID.x;
    if (j >= pc.count) return;
    float n0 = inputs[j].x, n = inputs[j].y, c = inputs[j].z;
''' + expr + '''
    float power = lb_stack_power(LB_EMPTY_STACK,0,n0,n,0.0,c,600.0);
    float tiny = lb_stack_power(LB_EMPTY_STACK,0,n0,n0,0.0,7.88860905221e-31,600.0);
    if (j%8 == 2) tiny = lb_wave_mod(3.0*n0*8.077935669463161e-28,4.0*n0*8.077935669463161e-28);
    if (j%8 == 4) {
        float t0 = n0*5.421010862427522e-20;
        tiny = t0*t0;
    }
    if (j%8 == 6) tiny = sqrt(n0*3.009265538105056e-36);
    if (j%16 == 8) {
        float t = n0*2.710505431213761e-20;
        float macSum = t*t+2.350988701644575e-38;
        tiny = macSum;
    }
    if (j%32 == 16) {
        LbStack pair = LB_EMPTY_STACK;
        pair.n[0] = 1; pair.n[1] = 2;
        pair.d[0] = 150; pair.d[1] = 75;
        tiny = lb_stack_power(pair,int((j/32)%2),1,1,0,1,600);
    }
    if (!bandGrid(int(j),int(pc.count))) power = -2.0;
    if (!rouletteGrid(int(j),int(pc.count))) power = -1.0;
    results[j] = vec4(exit2,lb_critical_q2(n0,n,c,exit2),power,j%2 == 0 ? tiny : exp(-float(j%8192)/64.0));
}
''')
        if precise:
            shader.write_text(shader.read_text().replace("float macSum =", "precise float macSum ="))
        spv = work / "probe.spv"
        run("glslangValidator", "-V", shader, "-o", spv)
        asm = subprocess.check_output(["spirv-dis", spv], text=True)
        print("Vulkan precise", precise, "NoContraction decorations",
              asm.count("NoContraction"), flush=True)
        if precise and asm.count("NoContraction") <= baseline:
            raise RuntimeError("missing precise decorations")
        if not precise:
            baseline = asm.count("NoContraction")
        words = struct.iter_unpack("<I", spv.read_bytes())
        (work / "probe.h").write_text(
            "static const uint32_t lightbsdf_vk_test_spv[] = {" +
            ",".join(hex(word) for word, in words) + "};\n")
        exe = work / "vk"
        run(cc, "-O1", "-ffunction-sections", "-Wl,--gc-sections", "-I"+str(root),
            host, work / "oracle.o", root / "lightrt_vkew.c", root / "lightrt_c_tri.c",
            root / "lightrt_c_subd.c", "-lm", "-ldl", "-lvulkan", "-o", exe)
        replay(exe, precise)


def output_probe(root, work, cc):
    """Replay the output_replay witness using the actual host expressions."""
    src = (root / "examples/spectral_pt/main.c").read_text()
    integral = re.search(r"^#define SP_YBAR_INTEGRAL .*", src, re.M)[0]
    channels = "\n".join(re.search(rf"float {c} = [^;]+;", src)[0] for c in "XYZ")
    rows = re.findall(r"to8\(([^()]+)\)", src.split("static int write_ppm", 1)[1])[:3]
    band = re.search(r"planes\[[^]]+\] = ([^;]+);", src)[1]
    code = work / "output.c"
    code.write_text(f"""#include <stdio.h>
#define NBANDS 80
{integral}
int main(void) {{
    int i=0, p=0, b=0, spp=3;
    float xyz[]={{12,6,3}}, exposure=2, bands[]={{10}};
    {channels}
    float values[] = {{{", ".join(rows)}, {band}}};
    return fwrite(values, sizeof(float), 4, stdout) != 4;
}}
""")
    run(cc, "-std=c11", "-ffp-contract=off", "-fno-fast-math", code, "-o", work / "output")
    values = struct.unpack("=4f", subprocess.check_output([work / "output"]))
    expected = [(737069, 4194304), (-3355629, 2147483648),
                (2189923, 134217728), (13981013, 4194304)]
    if [v.as_integer_ratio() for v in values] != expected:
        raise ValueError(f"linear RGB or EXR mean differs from output_replay: {values}")
    print("linear RGB and EXR mean match output_replay")


def production(root, work):
    """Validate all seven roulette binaries that ship with spectral_pt."""
    directory = root / "examples/spectral_pt/vk"
    for stage in ("shade", "light", "volume"):
        for surface in (("",) if stage == "volume" else ("", "_lb", "_glass")):
            name = f"spt_{stage}{surface}.spv"
            header = (directory / (name+".h")).read_text()
            tail = (directory / (name+".inc")).read_text() if surface else ""
            body = header.split("{", 1)[1].split("}", 1)[0]
            body = body.replace(f'#include "{name}.inc"', tail)
            body = re.sub(r"/\*.*?\*/", "", body, flags=re.S)
            words = [int(x, 0) for x in body.split(",") if x.strip()]
            path = work / name
            path.write_bytes(struct.pack(f"<{len(words)}I", *words))
            run("spirv-val", "--target-env", "vulkan1.1", path)
            asm = subprocess.check_output(["spirv-dis", path], text=True)
            if " Ceil " not in asm:
                raise ValueError(f"{name} missing grid rounding")
            for value in ((1e-18, 1e18, 250.0) if surface else ()) + (16777216.0,):
                if struct.unpack("<I", struct.pack("<f", value))[0] not in words:
                    raise ValueError(f"{name} missing constant {value}")
            print(name, len(words), "words validated")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", choices=["cuda", "vk", "production"])
    parser.add_argument("--root", type=Path, default=os.getenv("LIGHTRT_ROOT", "../lightrt"))
    parser.add_argument("--arch", default="sm_86")
    args = parser.parse_args()
    cc = os.getenv("CC", "cc")
    root = args.root.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.backend == "production":
            output_probe(root, work, cc)
            return production(root, work)
        run(cc, "-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-DFILM_GPU",
            "-I"+str(root / "examples/mtlxrender"), "-c", ORACLE, "-o", work / "oracle.o")
        if args.backend == "cuda":
            cuda(root, work, args.arch)
        else:
            vulkan(root, work, cc)


if __name__ == "__main__":
    main()
