// Host shim: compile the HIP/CUDA path-tracer kernel source as plain C++ (CPU only).
#pragma once
#include <math.h>
#include <string.h>
#define __device__
#define __global__
#define __host__
#define __forceinline__ inline
#define __shared__ static
#define __restrict__
struct _dim3 { unsigned x, y, z; };
static _dim3 threadIdx, blockIdx, blockDim, gridDim;
static inline void __syncthreads() {}
template <class T> static inline T atomicAdd(T *p, T v) { T o = *p; *p += v; return o; }
template <class T> static inline T atomicMax(T *p, T v) { T o = *p; if (v > *p) *p = v; return o; }
template <class T> static inline T atomicMin(T *p, T v) { T o = *p; if (v < *p) *p = v; return o; }
static inline float __saturatef(float x) { return x < 0 ? 0 : (x > 1 ? 1 : x); }
static inline float __int_as_float(int i) { float f; memcpy(&f, &i, 4); return f; }
static inline int __float_as_int(float f) { int i; memcpy(&i, &f, 4); return i; }
static inline unsigned __float_as_uint(float f) { unsigned u; memcpy(&u, &f, 4); return u; }
static inline float __uint_as_float(unsigned u) { float f; memcpy(&f, &u, 4); return f; }
static inline int min(int a, int b) { return a < b ? a : b; }
static inline int max(int a, int b) { return a > b ? a : b; }
