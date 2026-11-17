// Minimal HIP -> CUDA mapping so certify_albedo_gpu.hip builds with nvcc (-x cu).
// Rigor on NVIDIA (see doc/validation/certified-albedo.md): compile with --fmad=false (no
// FMA contraction); binary64 + - * / sqrt are IEEE correctly rounded by default
// (-prec-div/-prec-sqrt only affect binary32); double sin/cos are within 2 ulp
// (CUDA C Programming Guide, Table "Double-Precision Mathematical Standard Library
// Functions"), inside the certifier's 4 ulp + 1e-15 widening.
#pragma once
#include <cuda_runtime.h>
#define hipError_t cudaError_t
#define hipSuccess cudaSuccess
#define hipGetErrorString cudaGetErrorString
#define hipGetLastError cudaGetLastError
#define hipMalloc cudaMalloc
#define hipFree cudaFree
#define hipMemcpy cudaMemcpy
#define hipMemcpyHostToDevice cudaMemcpyHostToDevice
#define hipMemcpyDeviceToHost cudaMemcpyDeviceToHost
#define hipEvent_t cudaEvent_t
#define hipEventCreate cudaEventCreate
#define hipEventRecord cudaEventRecord
#define hipEventSynchronize cudaEventSynchronize
#define hipEventElapsedTime cudaEventElapsedTime
#define hipLaunchKernelGGL(kernel, grid, block, shmem, stream, ...) \
  kernel<<<(grid), (block), (shmem), (stream)>>>(__VA_ARGS__)
