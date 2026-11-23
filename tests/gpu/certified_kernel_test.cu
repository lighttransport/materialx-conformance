// CUDA/HIP offline compile check for the EXT-001 surrogate device kernel.
#ifdef __HIP__
#include <hip/hip_runtime.h>
#endif
#include "cert_surrogate_table.cuh"

extern "C" __global__ void certifiedKernelTest(float *out) {
    float wr, wt;
    certComposedGpuDevice(0.5f, 1.25f, 0.75f, 0.6666667f, &wr, &wt);
    out[0] = wr;
    out[1] = wt;
    out[2] = certFresnelGpu(0.015625f, 1.5f);
    out[3] = certFresnelGpu(0.9f, 1.5f);
    out[4] = certSmithLambdaGpu(0.001f);
    out[5] = certSmithLambdaGpu(32.0f);
    out[6] = certFresnelGpu(0.015625f, 0.625f);
    out[7] = certFresnelGpu(0.7454f, 1.5f);
}
