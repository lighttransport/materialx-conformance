/* Exhaustive accuracy check of mtlx_verified_sincos over every binary32 input.
 *
 * For each finite nonnegative magnitude m (2^31 - 2^23 inputs) the C result is
 * compared against MPFR sin/cos. MPFR reference values S are rounded to nearest
 * at REF_PREC bits, so |S - sin x| <= 2^-REF_PREC (|sin x| <= 1). The test
 * requires |out - S| <= 2^-20 - 2^-(REF_PREC-1), with the subtraction done
 * exactly in MPFR, which implies |out - sin x| <= 2^-20 rigorously.
 *
 * Negative inputs are checked bit-for-bit against the odd/even symmetry of the
 * positive result (sin(-x) = -sin(x), cos(-x) = cos(x)); together with the
 * positive sweep this covers all 2^32 inputs. Non-finite inputs are checked to
 * produce the canonical quiet NaN with the documented invalid flag.
 *
 * Usage: verified_sincos_exhaustive [threads] [stride]
 * stride > 1 checks every stride-th magnitude (quick mode).
 */
#include "verified_math.h"
#include "verified_float.h"
#include <inttypes.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define REF_PREC 96
#define FINITE_LIMIT UINT32_C(0x7f800000)
#define CHUNK UINT32_C(65536)

static uint32_t stride = 1;
static atomic_uint_fast32_t next_chunk;
static atomic_int failed;

typedef struct {
    uint64_t checked;
    double worst_sin, worst_cos;
    uint32_t worst_sin_input, worst_cos_input;
} Stats;

static float as_float(uint32_t bits) {
    float f; memcpy(&f, &bits, sizeof(f)); return f;
}

static int check_magnitude(uint32_t m, mpfr_t x, mpfr_t s, mpfr_t c, mpfr_t d,
                           mpfr_t bound, Stats *st) {
    MtlxVerifiedSinCos pos, neg;
    if (!mtlx_verified_sincos(m, &pos) || pos.invalid) {
        fprintf(stderr, "FAIL: call/invalid at %08" PRIx32 "\n", m);
        return 0;
    }
    uint32_t nm = m | UINT32_C(0x80000000);
    if (!mtlx_verified_sincos(nm, &neg) || neg.invalid ||
        neg.sin_bits != (pos.sin_bits ^ UINT32_C(0x80000000)) || neg.cos_bits != pos.cos_bits) {
        fprintf(stderr, "FAIL: symmetry at %08" PRIx32 "\n", nm);
        return 0;
    }
    mpfr_set_flt(x, as_float(m), MPFR_RNDN); /* exact */
    mpfr_sin_cos(s, c, x, MPFR_RNDN);
    /* d = out - S exactly (precision large enough for float - REF_PREC value). */
    mpfr_set_flt(d, as_float(pos.sin_bits), MPFR_RNDN);
    mpfr_sub(d, d, s, MPFR_RNDN);
    mpfr_abs(d, d, MPFR_RNDN);
    if (mpfr_cmp(d, bound) > 0) {
        fprintf(stderr, "FAIL: sin error %.6g at %08" PRIx32 "\n", mpfr_get_d(d, MPFR_RNDU), m);
        return 0;
    }
    double e = mpfr_get_d(d, MPFR_RNDU);
    if (e > st->worst_sin) { st->worst_sin = e; st->worst_sin_input = m; }
    mpfr_set_flt(d, as_float(pos.cos_bits), MPFR_RNDN);
    mpfr_sub(d, d, c, MPFR_RNDN);
    mpfr_abs(d, d, MPFR_RNDN);
    if (mpfr_cmp(d, bound) > 0) {
        fprintf(stderr, "FAIL: cos error %.6g at %08" PRIx32 "\n", mpfr_get_d(d, MPFR_RNDU), m);
        return 0;
    }
    e = mpfr_get_d(d, MPFR_RNDU);
    if (e > st->worst_cos) { st->worst_cos = e; st->worst_cos_input = m; }
    st->checked += 2;
    return 1;
}

static void *worker(void *arg) {
    Stats *st = arg;
    mpfr_t x, s, c, d, bound;
    mpfr_init2(x, 32); mpfr_init2(s, REF_PREC); mpfr_init2(c, REF_PREC);
    /* |out| <= 1 has ulp >= 2^-149 and S has REF_PREC bits: 160+REF_PREC bits is exact. */
    mpfr_init2(d, 160 + REF_PREC); mpfr_init2(bound, 160 + REF_PREC);
    mpfr_set_ui_2exp(bound, 1, -20, MPFR_RNDN);
    mpfr_t slack; mpfr_init2(slack, 32);
    mpfr_set_ui_2exp(slack, 1, -(REF_PREC - 1), MPFR_RNDN);
    mpfr_sub(bound, bound, slack, MPFR_RNDN); /* exact at this precision */
    mpfr_clear(slack);
    for (;;) {
        if (atomic_load(&failed)) break;
        uint_fast32_t k = atomic_fetch_add(&next_chunk, 1);
        uint64_t begin = (uint64_t)k * CHUNK;
        if (begin >= FINITE_LIMIT) break;
        uint64_t end = begin + CHUNK < FINITE_LIMIT ? begin + CHUNK : FINITE_LIMIT;
        uint64_t first = (begin + stride - 1) / stride * stride;
        for (uint64_t m = first; m < end; m += stride)
            if (!check_magnitude((uint32_t)m, x, s, c, d, bound, st)) { atomic_store(&failed, 1); break; }
    }
    mpfr_clear(x); mpfr_clear(s); mpfr_clear(c); mpfr_clear(d); mpfr_clear(bound);
    mpfr_free_cache();
    return NULL;
}

static int check_nonfinite(void) {
    /* infinities and every NaN payload, both signs */
    for (uint64_t m = FINITE_LIMIT; m <= UINT32_C(0x7fffffff); ++m) {
        for (int sign = 0; sign < 2; ++sign) {
            uint32_t in = (uint32_t)m | (sign ? UINT32_C(0x80000000) : 0);
            MtlxVerifiedSinCos out;
            unsigned want = m == FINITE_LIMIT || !(m & UINT32_C(0x00400000));
            if (!mtlx_verified_sincos(in, &out) || out.sin_bits != UINT32_C(0x7fc00000) ||
                out.cos_bits != UINT32_C(0x7fc00000) || out.invalid != want) {
                fprintf(stderr, "FAIL: non-finite %08" PRIx32 "\n", in);
                return 0;
            }
        }
    }
    return 1;
}

int main(int argc, char **argv) {
    if (!mtlx_verified_float_supported()) return 77;
    unsigned threads = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 10) : 8;
    if (argc > 2) stride = (uint32_t)strtoul(argv[2], NULL, 10);
    if (threads < 1 || threads > 256 || stride < 1) return 2;
    if (!check_nonfinite()) return 1;
    pthread_t *tid = calloc(threads, sizeof *tid);
    Stats *st = calloc(threads, sizeof *st);
    if (!tid || !st) return 2;
    for (unsigned i = 0; i < threads; ++i)
        if (pthread_create(&tid[i], NULL, worker, &st[i])) return 2;
    Stats total = {0};
    for (unsigned i = 0; i < threads; ++i) {
        pthread_join(tid[i], NULL);
        total.checked += st[i].checked;
        if (st[i].worst_sin > total.worst_sin) { total.worst_sin = st[i].worst_sin; total.worst_sin_input = st[i].worst_sin_input; }
        if (st[i].worst_cos > total.worst_cos) { total.worst_cos = st[i].worst_cos; total.worst_cos_input = st[i].worst_cos_input; }
    }
    free(tid); free(st);
    if (atomic_load(&failed)) return 1;
    uint64_t expected = 2 * (((uint64_t)FINITE_LIMIT + stride - 1) / stride);
    if (total.checked != expected) {
        fprintf(stderr, "FAIL: checked %" PRIu64 " expected %" PRIu64 "\n", total.checked, expected);
        return 1;
    }
    printf("PASS: stride %" PRIu32 ": %" PRIu64 " finite inputs (both signs) + %" PRIu64
           " non-finite; |sin err| <= %.9g at %08" PRIx32 ", |cos err| <= %.9g at %08" PRIx32
           " (bound 2^-20 = %.9g, MPFR-%d reference)\n",
           stride, total.checked, (uint64_t)2 * (UINT32_C(0x80000000) - FINITE_LIMIT),
           total.worst_sin, total.worst_sin_input, total.worst_cos, total.worst_cos_input,
           1.0 / (1 << 20), REF_PREC);
    return 0;
}
