/* Exhaustive flush-to-zero robustness of mtlx_verified_sincos (x86 SSE).
 *
 * GPU drivers may flush binary32 subnormals (Vulkan leaves denormal behaviour
 * implementation-defined unless shaderDenormPreserveFloat32 is enabled). This
 * evaluates the exact strict C algorithm for every finite binary32 input twice,
 * with MXCSR in IEEE mode and with FTZ+DAZ set, and requires bit-identical
 * outputs. Passing shows that the finite path never produces or consumes a
 * subnormal that affects the result, so the GPU port's bits (and hence the Lean
 * 2^-20 theorem) do not depend on the device's denormal mode.
 *
 * The environment probe in verified_float.c rejects FTZ/DAZ by design; this
 * test bypasses it by including the implementation with a stubbed probe.
 */
#if !defined(__x86_64__) && !defined(__i386__)
int main(void) { return 77; }
#else
#include "verified_float.h"
int mtlx_ftz_probe_stub(void);
#define mtlx_verified_float_supported mtlx_ftz_probe_stub
#include "verified_math.c"
#undef mtlx_verified_float_supported
int mtlx_ftz_probe_stub(void) { return 1; }

#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <xmmintrin.h>

#define CHUNK UINT32_C(1048576)
static atomic_uint next_chunk;
static atomic_int failed;
static atomic_ullong checked;

static void *worker(void *arg) {
    (void)arg;
    unsigned ieee = _mm_getcsr() & ~0x8040u, ftz = ieee | 0x8040u;
    unsigned long long local = 0;
    for (;;) {
        uint64_t begin = (uint64_t)atomic_fetch_add(&next_chunk, 1) * CHUNK;
        if (begin >= UINT32_C(0x7f800000) || atomic_load(&failed)) break;
        uint64_t end = begin + CHUNK;
        if (end > UINT32_C(0x7f800000)) end = UINT32_C(0x7f800000);
        for (uint64_t m = begin; m < end; ++m) {
            MtlxVerifiedSinCos a, b;
            _mm_setcsr(ieee);
            int ra = mtlx_verified_sincos((uint32_t)m, &a);
            _mm_setcsr(ftz);
            int rb = mtlx_verified_sincos((uint32_t)m, &b);
            _mm_setcsr(ieee);
            if (!ra || !rb || a.sin_bits != b.sin_bits || a.cos_bits != b.cos_bits || a.invalid != b.invalid) {
                fprintf(stderr, "FAIL: FTZ/DAZ changes %08" PRIx32 ": %08" PRIx32 ",%08" PRIx32
                        " vs %08" PRIx32 ",%08" PRIx32 "\n", (uint32_t)m, a.sin_bits, a.cos_bits,
                        b.sin_bits, b.cos_bits);
                atomic_store(&failed, 1);
                return NULL;
            }
            ++local;
        }
    }
    atomic_fetch_add(&checked, local);
    return NULL;
}

int main(int argc, char **argv) {
    unsigned threads = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 10) : 8;
    if (threads < 1 || threads > 256) return 2;
    /* Sanity: FTZ+DAZ really flushes in this environment. */
    unsigned csr = _mm_getcsr();
    _mm_setcsr(csr | 0x8040u);
    volatile float tiny = 1e-38f, scale = 0.01f, flushed = tiny * scale;
    _mm_setcsr(csr & ~0x8040u);
    volatile float kept = tiny * scale;
    _mm_setcsr(csr);
    if (flushed != 0.0f || kept == 0.0f) { fprintf(stderr, "FTZ mode not effective\n"); return 2; }
    pthread_t tid[256];
    for (unsigned i = 0; i < threads; ++i) if (pthread_create(&tid[i], NULL, worker, NULL)) return 2;
    for (unsigned i = 0; i < threads; ++i) pthread_join(tid[i], NULL);
    if (atomic_load(&failed)) return 1;
    if (atomic_load(&checked) != UINT32_C(0x7f800000)) return 1;
    printf("PASS: %llu finite magnitudes give bit-identical sin/cos with FTZ+DAZ and IEEE subnormals "
           "(the small-input branch returns subnormal inputs unchanged without arithmetic)\n",
           (unsigned long long)atomic_load(&checked));
    return 0;
}
#endif
