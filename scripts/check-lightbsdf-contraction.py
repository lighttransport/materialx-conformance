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
    print("thirds: 50331648 sampled wavelengths passed")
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


def third_helper(root, cuda):
    directory = root / "examples/spectral_pt"
    src = (directory / ("spt_kernel.h" if cuda else "vk/spt_shade.comp")).read_text()
    qualifier = "SPT_FN " if cuda else ""
    start = src.index(qualifier + "float spt_third_nm(")
    helper = src[start:src.index("\n}", start)+2].replace("SPT_LAMBDA", "LAMBDA")
    helper = helper.replace("LAMBDA0", "380.0f").replace("LAMBDA1", "780.0f")
    return helper


def thirds_probe(root, cuda):
    qualifier = "SPT_FN " if cuda else ""
    return third_helper(root, cuda) + "\n" + qualifier + """bool thirdGrid(int first, int stride) {
    for (int k = first; k < 16777216; k += stride) {
        for (int j = 0; j < 3; ++j) {
            int phase = (3*k + j*16777216) % 50331648;
            float nm = spt_third_nm(float(k)/16777216.0f, j);
            // The device oracle also rounds its integer conversion and scaling.
            float ref = 380.0f + float(phase)*(400.0f/50331648.0f);
            float diff = nm-ref;
            if (!(nm >= 380.0f && nm <= 780.0f && diff >= -0.0004f && diff <= 0.0004f))
                return false;
            if ((j == 1 && k == 11184810 || j == 2 && k == 5592405) && nm != 780.0f)
                return false;
        }
    }
    return true;
}
"""


def gather_probe(root):
    """Host-rounded inputs for the shared particle/view/flush packet."""
    light = (root / "examples/spectral_pt/vk/spt_light.glsl").read_text()
    start = light.index("vec4 third_packet(")
    packet = light[start:light.index("\n}", start)+2]

    def f32(x):
        return struct.unpack("<f", struct.pack("<f", x))[0]

    rows = []
    # SPT_VIEW_PASS draws for seeds 58645, 53760, 29721, 61118, 18974, 49881.
    grid = 1 << 24
    near = 0
    for k in (267, 5592334, 11184838, 16777062, 5592654, 5592532):
        for n in range(16, 65):
            for i in range(n):
                turn = 3*n*grid
                if any(abs(3*(i*grid+k)+j*n*grid-turn)*4000000 <= turn for j in range(3)):
                    near += 1
                elif n not in (16, 17, 64) or k in (5592654, 5592532):
                    continue
                hero = f32(f32(i+k/grid)/n)
                ideal = [380 + 400*((3*(i*grid+k)+j*n*grid) % (3*n*grid))/(3*n*grid)
                         for j in range(3)]
                rows.append("vec4(" + ",".join(map(str, [hero]+ideal)) + ")")
    if near != 136:
        raise ValueError(f"expected 136 near-seam samples, got {near}")
    print(f"Vulkan gathering inputs: {len(rows)} strata, {near} near seam")
    return packet + "\nconst vec4 strata[] = vec4[](\n" + ",\n".join(rows) + """
);
bool gatherGrid(int first, int stride) {
    for (int i=first; i<strata.length(); i+=stride) {
        vec4 ref = strata[i];
        vec4 nm = third_packet(ref.x);
        if (!(nm.w == nm.x && all(lessThanEqual(abs(nm.xyz-ref.yzw),vec3(0.0002)))))
            return false;
    }
    return third_packet(1.0).x == 380.0;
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
    source.write_text(roulette_probe(root, True) + thirds_probe(root, True) + band_probe(root, True) + '''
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
    if (!thirdGrid(j,blockDim.x*gridDim.x)) power = -3.0f;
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


def scene_sampler(asm):
    """Keep shared IDs across sampler and illuminant functions, including D65 data."""
    functions = dict(re.findall(r"^ *(%\d+) = (OpFunction .*?OpFunctionEnd)", asm, re.M | re.S))
    stratum, = [key for key, body in functions.items() if body.count("OpUMod ") == 2]
    def calls(body):
        return re.findall(r"OpFunctionCall %\d+ (%\d+)", body)
    hero, = [body for body in functions.values()
             if len(calls(body)) == 6 and len(set(calls(body))) == 2
             and body.count("OpCompositeConstruct") == 2]
    phase, invert = calls(hero)[:2]
    if calls(hero) != [phase, invert]*3:
        raise ValueError("unexpected wavelength lane calls")
    constants = dict(re.findall(r"^ *(%\d+) = OpConstant %\d+ (\S+)", asm, re.M))
    scene, = re.findall(r"OpDecorate (%\d+) Binding 12\b", asm)
    # The illumination function reads the flag and the selected light word.
    reads = rf"OpAccessChain %\d+ {scene} "
    illum, = [body for body in functions.values() if len(re.findall(reads, body)) == 2]
    fallback, = calls(illum)
    d65 = functions[fallback]
    table, = set(re.findall(r"OpVariable %\d+ Function (%\d+)", d65))
    values, = re.findall(rf"^ *{table} = (OpConstantComposite .*?)$", asm, re.M)
    if len(values.split()) != 83:
        raise ValueError("expected 81 D65 samples")
    ids = {scene: "scene", invert: "invert", phase: "phase", stratum: "stratum"}
    def rename(m):
        key = m[0]
        if key in constants:
            return constants[key]
        return ids.setdefault(key, "%" + str(len(ids)))
    return re.sub(r"%\d+", rename, "\n".join(
        line.strip() for line in "\n".join((functions[stratum], functions[phase], functions[invert], hero,
                                             illum, d65, table + " = " + values)).splitlines()))+"\n"


def check_scene_sampler(root, work):
    if "float vksp_stratum(" not in (root/"vk/shaders/spectral.glsl").read_text():
        raise ValueError("wavelength-vk requires the corrected LightRT sampler. Use --root with LightRT 1b3342e.")
    directory = root / "vk/shaders"
    body = (directory/"trace_materialx_path.spv.h").read_text().split("{", 1)[1]
    for suffix in ("inc", "inc2"):
        name = "trace_materialx_path.spv."+suffix
        if f'#include "{name}"' in body:
            body = body.replace(f'#include "{name}"', (directory/name).read_text())
    body = re.sub(r"/\*.*?\*/", "", body.split("}", 1)[0], flags=re.S)
    words = [int(x, 0) for x in body.split(",") if x.strip()]
    path = work/"scene.spv"
    path.write_bytes(struct.pack(f"<{len(words)}I", *words))
    run("spirv-val", "--target-env", "vulkan1.2", path)
    asm = subprocess.check_output(["spirv-dis", "--raw-id", path], text=True)
    if scene_sampler(asm) != ORACLE.with_name("spectral_wavelength.spvasm.txt").read_text():
        raise ValueError("unreviewed scene sampler or illuminant")


def vulkan(root, work, cc, wavelength=False):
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
    if wavelength:
        check_scene_sampler(root, work)
        # Each dispatch creates a fresh engine.
        host.write_text(host.read_text().replace("static vk_pipeline pipe;", "vk_pipeline pipe = {0};")
                        .replace("return ok;", "vk_pipeline_destroy(e, &pipe); return ok;", 1))
        source = (root / "vk/shaders/spectral.glsl").read_text()
        def body(signature):
            start = source.index(signature)
            return source[start:source.index("\n}", start)+2]+"\n"
        shader = work / "wavelength.comp"
        layout = (root/"tests/lightbsdf_spectral_vk_test.comp").read_text()
        unpack = layout[layout.index("  LbsParams p;"):layout.index("  vec3 wo = v3(")]
        shader.write_text("""#version 460
#extension GL_GOOGLE_include_directive : require
#define LB_OPAQUE_FILM
layout(constant_id = 3) const uint FILMS = 7u;
#include "lightbsdf.glsl"
#include "lightbsdf_spectral.glsl"
layout(local_size_x=64) in;
layout(binding=0,std430) readonly buffer In { float specScene[]; };
layout(binding=1,std430) writeonly buffer Out { vec4 results[]; };
layout(push_constant) uniform Push { uint mode, count, samples, seed; } pc;
""" + source[:source.index("// sp_cmf:")] +
                          body("float vksp_fluor_exc_cos(") + body("bool vksp_fluor_sample(") +
                          layout[layout.index("float f(uint"):layout.index("void main()")].replace("in_[", "specScene[") + """
void main() {
    uint i = gl_GlobalInvocationID.x;
    if (i >= pc.count) return;
    if (i >= pc.count - 641u) {
        uint o = 8192u;
""" + unpack + """
        if (i >= pc.count - 240u) {
            uint r = i - (pc.count - 240u);
            float offset = r%3u == 0u ? 0.0 : r%3u == 1u ? 0.5 : 1.0;
            vec3 wi;
            float nmIn, weight, pdfDir;
            bool ok = vksp_fluor_sample(p,vec3(0,0,1),0,0,(float(r/3u)+0.5)/80.0,
                                        offset,wi,nmIn,weight,pdfDir);
            results[i] = vec4(nmIn,weight,pdfDir,ok ? 1.0 : 0.0);
            return;
        }
        float lam = 380.5 + float(i - (pc.count - 641u));
        vec3 n = vec3(0,0,1);
        results[i] = vec4(lbs_fluor_emission(p,lam),lbs_fluor_kernel(p,n,n,450.5,lam),
                          specScene[i - (pc.count - 641u)],vksp_illum(lam));
        return;
    }
    vec3 nm, pdf;
    uint base = 804u+4u*(i/3u);
    float u = vksp_stratum(uint(specScene[base+1]),uint(specScene[base+2]),specScene[base]);
    vksp_hero(u,nm,pdf);
    uint j = i%3u;
    results[i] = vec4(nm[j],pdf[j],vksp_illum(nm[j]),1.0/(3.0*pdf[j]));
}
""")
        spv = work / "wavelength.spv"
        run("glslangValidator", "-V", "-I"+str(root/"vk/shaders"), shader, "-o", spv)
        run("spirv-val", spv)
        (work / "probe.h").write_text(
            "static const uint32_t lightbsdf_vk_test_spv[] = {" +
            ",".join(hex(w) for w, in struct.iter_unpack("<I", spv.read_bytes())) + "};\n")
        mr = root / "examples/mtlxrender"
        run(cc, "-O1", "-ffp-contract=off", "-ffunction-sections", "-Wl,--gc-sections",
            "-I"+str(root), "-I"+str(mr), host, ORACLE.with_name("spectral_wavelength.c"),
            mr/"wavelength_sampler.c", root/"lightrt_vkew.c", root/"lightrt_c_tri.c",
            root/"lightrt_c_subd.c", "-lm", "-ldl", "-lvulkan", "-o", work/"wl")
        return run(work/"wl")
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
        shader.write_text("#version 460\n" + roulette_probe(root, False) + thirds_probe(root, False) + gather_probe(root) + band_probe(root, False) + production + '''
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
    if (!thirdGrid(int(j),int(pc.count))) power = -3.0;
    if (!gatherGrid(int(j),int(pc.count))) power = -4.0;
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


# Alpha-normalized function body for LightBsdfFilmWrap.shaderThird.
# Match complete control flow and operands, including the input to Floor.
# Numeric result IDs are local to the helper. Named IDs identify types
# and constants in stripped spirv-dis output.
THIRD_BODY = """
%fn = OpFunction %float None %signature
%hero = OpFunctionParameter %_ptr_Function_float
%lane = OpFunctionParameter %_ptr_Function_int
%entry = OpLabel
%result = OpVariable %_ptr_Function_float Function
OpSelectionMerge %exit None
OpSwitch %uint_0 %start
%start = OpLabel
%j = OpLoad %int %lane
%first = OpIEqual %bool %j %int_1
OpSelectionMerge %merge None
OpBranchConditional %first %one %other
%other = OpLabel
%j2 = OpLoad %int %lane
%second = OpIEqual %bool %j2 %int_2
%rest = OpSelect %float %second %float_0_666666687 %float_0
OpBranch %merge
%one = OpLabel
OpBranch %merge
%merge = OpLabel
%offset = OpPhi %float %float_0_333333343 %one %rest %other
%h = OpLoad %float %hero
%x = OpFAdd %float %h %offset
%j3 = OpLoad %int %lane
%first2 = OpIEqual %bool %j3 %int_1
%cut = OpSelect %float %first2 %float_0_666666687 %float_0_333333343
%atOne = OpFOrdEqual %bool %x %float_1
%h2 = OpLoad %float %hero
%before = OpFOrdLessThan %bool %h2 %cut
%early = OpLogicalAnd %bool %atOne %before
OpSelectionMerge %normal None
OpBranchConditional %early %endpoint %normal
%endpoint = OpLabel
OpStore %result %float_780
OpBranch %exit
%normal = OpLabel
%floor = OpExtInst %float %glsl Floor %x
%u = OpFSub %float %x %floor
%scale = OpFMul %float %float_400 %u
%nm = OpFAdd %float %float_380 %scale
OpStore %result %nm
OpBranch %exit
%exit = OpLabel
%out = OpLoad %float %result
OpReturnValue %out
OpFunctionEnd
"""


def verify_thirds(asm):
    """Fail closed on changes to the reviewed SPIR-V arithmetic or branches."""
    if re.search(r"OpName |OpMemberName |FPFastMathMode", asm):
        raise ValueError("expected stripped SPIR-V without fast math decorations")
    glsl = re.search(r'(%\d+) = OpExtInstImport "GLSL.std.450"', asm)[1]
    signature = re.search(r'(%\d+) = OpTypeFunction %float %_ptr_Function_float %_ptr_Function_int\s', asm)[1]
    for value in ("0", "1", "380", "400", "780", "0.333333343", "0.666666687"):
        label = "%float_" + value.replace(".", "_")
        if f"{label} = OpConstant %float {value}\n" not in asm:
            raise ValueError(f"unexpected sampler constant {label}")
    for decl in ("%float = OpTypeFloat 32", "%int = OpTypeInt 32 1",
                 "%int_1 = OpConstant %int 1", "%int_2 = OpConstant %int 2",
                 "%uint_0 = OpConstant %uint 0"):
        if decl + "\n" not in asm:
            raise ValueError(f"missing {decl}")
    expected = THIRD_BODY.split()
    for body in re.findall(r"%\d+ = OpFunction %float None %\d+\s.*?OpFunctionEnd", asm, re.S):
        tokens = body.split()
        if len(tokens) != len(expected):
            continue
        ids = {"%glsl": glsl, "%signature": signature}
        for token, want in zip(tokens, expected):
            if re.fullmatch(r"%\d+", token):
                if want in ("%float", "%int", "%bool") or "_" in want or not want.startswith("%"):
                    break
                if ids.setdefault(want, token) != token:
                    break
            elif token != want:
                break
        else:
            if len(set(ids.values())) == len(ids) and f"OpFunctionCall %float {ids['%fn']} " in asm:
                return
    raise ValueError("no called sampler matching shaderThird")


def third_source(root, work):
    source = work / "third.cu"
    source.write_text(third_helper(root, True).replace("SPT_FN", "static __device__ inline") +
                      '\nextern "C" __global__ void sample(float *out, float hero, int j) {'
                      ' *out = spt_third_nm(hero, j); }\n')
    return source


def check_ptx(root, work, arch):
    """Compare an isolated CUDA lowering with shaderThird (nvcc 12.4)."""
    source = third_source(root, work)
    target = work / "third.ptx"
    for fuse in ("false", "true"):
        run("nvcc", "-O2", "-arch="+arch, "--fmad="+fuse, "-ptx", source, "-o", target)
        verify_ptx(target.read_text(), fuse == "true")
        print("CUDA PTX --fmad="+fuse, "matches shaderThird")


def verify_ptx(ptx, fused):
    body = ptx.split(".visible .entry sample(", 1)[1].split("}", 1)[0]
    body = re.sub(r"\.reg [^;]+;", "", body)
    rn = "" if fused else ".rn"
    out = "%f11" if fused else "%f12"
    scale = ("fma.rn.f32 %f11, %f10, 0f43C80000, 0f43BE0000;" if fused else
             "mul.rn.f32 %f11, %f10, 0f43C80000; add.rn.f32 %f12, %f11, 0f43BE0000;")
    expected = f"""
        .param .u64 sample_param_0,
        .param .f32 sample_param_1,
        .param .u32 sample_param_2
    )
    {{
        ld.param.u64 %rd1, [sample_param_0];
        ld.param.f32 %f5, [sample_param_1];
        ld.param.u32 %r1, [sample_param_2];
        setp.eq.s32 %p1, %r1, 2;
        selp.f32 %f6, 0f3F2AAAAB, 0f00000000, %p1;
        setp.eq.s32 %p2, %r1, 1;
        selp.f32 %f7, 0f3EAAAAAB, %f6, %p2;
        add{rn}.f32 %f1, %f7, %f5;
        selp.f32 %f8, 0f3F2AAAAB, 0f3EAAAAAB, %p2;
        setp.eq.f32 %p3, %f1, 0f3F800000;
        setp.gt.f32 %p4, %f8, %f5;
        and.pred %p5, %p4, %p3;
        mov.f32 {out}, 0f44430000;
        @%p5 bra $L__BB0_2;
        cvt.rmi.f32.f32 %f9, %f1;
        sub{rn}.f32 %f10, %f1, %f9;
        {scale}
    $L__BB0_2:
        cvta.to.global.u64 %rd2, %rd1;
        st.global.f32 [%rd2], {out};
        ret;
    """
    if body.split() != expected.split():
        raise ValueError("unexpected PTX sampler lowering, review against shaderThird")


def verify_sass(asm, fused):
    """Check the complete sm_86 sample entry through EXIT, including predicates."""
    if asm.count("Function :") != 1 or "Function : sample\n" not in asm or "code for sm_86\n" not in asm:
        raise ValueError("expected one sm_86 sample kernel")
    common = """
        IMAD.MOV.U32 R1, RZ, RZ, c[0x0][0x28]
        IMAD.MOV.U32 R0, RZ, RZ, c[0x0][0x16c]
        MOV R2, 0x3f2aaaab
        IMAD.MOV.U32 R5, RZ, RZ, 0x44430000
        ULDC.64 UR4, c[0x0][0x118]
        ISETP.NE.AND P0, PT, R0.reuse, 0x2, PT
        ISETP.NE.AND P1, PT, R0, 0x1, PT
        FSEL R0, RZ, 0.6666666865348815918, P0
        FSEL R2, R2, 0.3333333432674407959, !P1
        FSEL R0, R0, 0.3333333432674407959, P1
        FADD R0, R0, c[0x0][0x168]
        FSETP.NEU.AND P0, PT, R0, 1, PT
        FSETP.GT.AND P0, PT, R2, c[0x0][0x168], !P0
    """
    tail = """
        IMAD.MOV.U32 R2, RZ, RZ, c[0x0][0x160]
        @!P0 FRND.FLOOR R3, R0
        @!P0 MOV R7, 0x43c80000
        @!P0 FADD R4, R0, -R3
        MOV R3, c[0x0][0x164]
        @!P0 FFMA R5, R4, R7, 380
    """ if fused else """
        MOV R2, c[0x0][0x160]
        @!P0 FRND.FLOOR R3, R0
        @!P0 FADD R3, R0, -R3
        @!P0 FMUL R4, R3, 400
        IMAD.MOV.U32 R3, RZ, RZ, c[0x0][0x164]
        @!P0 FADD R5, R4, 380
    """
    expected = [line.strip() for line in (common + tail).splitlines() if line.strip()]
    expected += ["STG.E [R2.64], R5", "EXIT"]
    ops = re.findall(r"^\s*/\*([0-9a-f]+)\*/\s*([^;\n]+);", asm, re.M)
    if len(ops) < len(expected):
        raise ValueError("truncated sampler disassembly")
    for i, (address, op) in enumerate(ops[:len(expected)]):
        if int(address, 16) != 16*i or " ".join(op.split()) != expected[i]:
            raise ValueError(f"unexpected SASS at {address}: {op.strip()} (wanted {expected[i]})")


def check_sass(root, work, arch, cc, execute):
    if arch != "sm_86":
        raise ValueError("the reviewed SASS schedule is for sm_86")
    source = third_source(root, work)
    target = work / "third.cubin"
    runner = work / "run-cubin"
    if execute:
        run(cc, "-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math",
            ORACLE.with_name("lightbsdf_film_sass.c"), "-lcuda", "-lm", "-o", runner)
    for fuse in ("false", "true"):
        run("nvcc", "-O2", "-arch="+arch, "--fmad="+fuse, "-cubin", source, "-o", target)
        asm = subprocess.check_output(["cuobjdump", "--dump-sass", target], text=True)
        verify_sass(asm, fuse == "true")
        print("CUDA SASS --fmad="+fuse, "matches sassThird", flush=True)
        if execute:
            run(runner, target, "1" if fuse == "true" else "0")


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
            if stage in ("shade", "light") and not surface:
                verify_thirds(asm)
                print(name, "matches shaderThird")
            if " Ceil " not in asm:
                raise ValueError(f"{name} missing grid rounding")
            for value in ((1e-18, 1e18, 250.0) if surface else ()) + (16777216.0,):
                if struct.unpack("<I", struct.pack("<f", value))[0] not in words:
                    raise ValueError(f"{name} missing constant {value}")
            print(name, len(words), "words validated")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", choices=["wavelength-vk", "cuda", "vk", "production", "ptx", "sass", "cubin", "production-sass", "production-cubin"])
    parser.add_argument("--build", type=Path, help="reuse a production sm_86 build directory")
    parser.add_argument("--root", type=Path, default=os.getenv("LIGHTRT_ROOT", "../lightrt"))
    parser.add_argument("--arch", default="sm_86")
    args = parser.parse_args()
    cc = os.getenv("CC", "cc")
    root = args.root.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.backend == "wavelength-vk":
            return vulkan(root, work, cc, wavelength=True)
        if args.backend.startswith("production-"):
            import spectral_cuda
            return spectral_cuda.check(root, work, args.build, args.backend == "production-cubin", cc)
        if args.backend in ("sass", "cubin"):
            return check_sass(root, work, args.arch, cc, args.backend == "cubin")
        if args.backend == "ptx":
            return check_ptx(root, work, args.arch)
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
