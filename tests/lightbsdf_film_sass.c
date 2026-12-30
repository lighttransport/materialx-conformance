// Run the exact cubin checked by check-lightbsdf-contraction.py.
#include <cuda.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(call) do { \
    CUresult status = (call); \
    if (status != CUDA_SUCCESS) { \
        fprintf(stderr, "%s failed (%d)\n", #call, (int)status); \
        exit(1); \
    } \
} while (0)

enum { N = 1 << 24 };

static int check(CUfunction sample, CUdeviceptr out, int fused, int lane, int k) {
    float hero = (float)k/N;
    void *args[] = {&out, &hero, &lane};
    CHECK(cuMemsetD32(out, 0x7fc00000u, 1));
    CHECK(cuLaunchKernel(sample, 1, 1, 1, 1, 1, 1, 0, NULL, args, NULL));
    float got;
    CHECK(cuMemcpyDtoH(&got, out, sizeof got));
    // Use exact integer phase for wrap classification, independent of
    // the device's floating-point comparison against the complement.
    int phase = 3*k + lane*N;
    double ideal = 380 + 400.0*(phase % (3*N))/(3*N);
    float x = hero + lane/3.0f;
    float u = x - (phase >= 3*N);
    float expected = fused ? fmaf(400, u, 380) : 380 + 400*u;
    if (got != expected || !(fabs(got-ideal) <= 0.0002)) {
        fprintf(stderr, "lane %d draw %d got %a expected %a ideal %.12g\n",
                lane, k, got, expected, ideal);
        return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    CUdevice dev;
    CUcontext ctx;
    CUmodule module;
    CUfunction sample;
    CUdeviceptr out;
    CHECK(cuInit(0));
    CHECK(cuDeviceGet(&dev, 0));
    CHECK(cuDevicePrimaryCtxRetain(&ctx, dev));
    CHECK(cuCtxSetCurrent(ctx));
    CHECK(cuModuleLoad(&module, argv[1]));
    CHECK(cuModuleGetFunction(&sample, module, "sample"));
    CHECK(cuMemAlloc(&out, sizeof(float)));
    int count = 0;
    for (int j = 0; j < 3; ++j) {
        for (int b = 0; b < 80; ++b) {
            // Invert b/80 = k/N + j/3 modulo one, rounding down.
            int center = (int)(((3*b - 80*j + 240) % 240)*(long long)N/240);
            for (int d = -2; d <= 2; ++d) {
                if (check(sample, out, atoi(argv[2]), j, (center+d+N)%N)) return 1;
                ++count;
            }
        }
    }
    CHECK(cuMemFree(out));
    CHECK(cuModuleUnload(module));
    CHECK(cuDevicePrimaryCtxRelease(dev));
    printf("%d cubin samples around all band boundaries passed\n", count);
    return 0;
}
