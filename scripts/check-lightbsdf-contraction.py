#!/usr/bin/env python3
"""Replay isolated LightRT stack estimates against the uncontracted C oracle."""
import argparse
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


def cuda(root, work, arch):
    header = root / "examples/mtlxrender/lightbsdf.h"
    source = work / "probe.cu"
    source.write_text('''
#define LB_FN static __device__ inline
#include "lightbsdf.h"
__global__ void probe(float4 *data) {
    int j = blockIdx.x*blockDim.x+threadIdx.x;
    float n0 = data[j].x, n = data[j].y, c = data[j].z;
''' + estimate(header.read_text()) + '''
    data[j] = make_float4(exit2,lb_critical_q2(n0,n,c,exit2),0,0);
}
extern "C" int dispatch(const float in[][4], float out[][4], int rows) {
    float4 *data;
    size_t bytes = rows*sizeof(float4);
    if (rows%128 || cudaMalloc(&data,bytes) != cudaSuccess) return 0;
    if (cudaMemcpy(data,in,bytes,cudaMemcpyHostToDevice) != cudaSuccess) return 0;
    probe<<<rows/128,128>>>(data);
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
        print("CUDA --fmad="+fuse, "FFMA instructions", sass.count("FFMA"), flush=True)
        if fuse == "false" and "FFMA" in sass:
            raise RuntimeError("unexpected FFMA in uncontracted CUDA probe")
        run(exe, "--separate") if fuse == "false" else run(exe)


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
    start = src.index("float lb_critical_q2(")
    critical = src[start:src.index("\n}", start)+2]
    shader = work / "probe.comp"
    for precise in (False, True):
        expr = estimate(src)
        if precise:
            expr = expr.replace("float exit2", "precise float exit2")
        shader.write_text("#version 460\n" + critical + '''
layout(local_size_x=64) in;
layout(binding=0,std430) readonly buffer In { vec4 inputs[]; };
layout(binding=1,std430) writeonly buffer Out { vec4 results[]; };
layout(push_constant) uniform Push { uint mode, count, samples, seed; } pc;
void main() {
    uint j = gl_GlobalInvocationID.x;
    if (j >= pc.count) return;
    float n0 = inputs[j].x, n = inputs[j].y, c = inputs[j].z;
''' + expr + '''
    results[j] = vec4(exit2,lb_critical_q2(n0,n,c,exit2),0,0);
}
''')
        spv = work / "probe.spv"
        run("glslangValidator", "-V", shader, "-o", spv)
        asm = subprocess.check_output(["spirv-dis", spv], text=True)
        print("Vulkan precise", precise, "NoContraction decorations",
              asm.count("NoContraction"), flush=True)
        if precise and "NoContraction" not in asm:
            raise RuntimeError("missing precise decorations")
        words = struct.iter_unpack("<I", spv.read_bytes())
        (work / "probe.h").write_text(
            "static const uint32_t lightbsdf_vk_test_spv[] = {" +
            ",".join(hex(word) for word, in words) + "};\n")
        exe = work / "vk"
        run(cc, "-O1", "-ffunction-sections", "-Wl,--gc-sections", "-I"+str(root),
            host, work / "oracle.o", root / "lightrt_vkew.c", root / "lightrt_c_tri.c",
            root / "lightrt_c_subd.c", "-lm", "-ldl", "-lvulkan", "-o", exe)
        run(exe, "--separate") if precise else run(exe)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", choices=["cuda", "vk"])
    parser.add_argument("--root", type=Path, default=os.getenv("LIGHTRT_ROOT", "../lightrt"))
    parser.add_argument("--arch", default="sm_86")
    args = parser.parse_args()
    cc = os.getenv("CC", "cc")
    root = args.root.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        run(cc, "-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-DFILM_GPU",
            "-I"+str(root / "examples/mtlxrender"), "-c", ORACLE, "-o", work / "oracle.o")
        if args.backend == "cuda":
            cuda(root, work, args.arch)
        else:
            vulkan(root, work, cc)


if __name__ == "__main__":
    main()
