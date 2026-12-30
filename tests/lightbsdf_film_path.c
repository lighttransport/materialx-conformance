// Replay LightBsdfFilmPath.pixel_replay through LightRT's CPU accumulator.
#include "spt_kernel.h"
#include <stdio.h>

_Static_assert(SPT_NLAMBDA == 4 && SPT_NBANDS == 80, "spectral grid changed");

// Replay the four-lane decision at every grid point produced by spt_rnd.
static int roulette_grid(float largest, unsigned expected) {
    // Reference-only correction. Leave production throughput untouched.
    float cutoff = fminf(largest, 0.95f);
    float probability = ceilf(cutoff*0x1p24f)*0x1p-24f;
    if (probability != expected*0x1p-24f) return 1;
    unsigned kept = 0;
    for (unsigned k = 0; k < (1u << 24); ++k) {
        SptPath p = {0};
        p.T[0] = largest*0.5f;
        p.T[3] = largest;
        int alive = spt_roulette(&p, k*0x1p-24f, 0.95f);
        if (alive != (k < expected) || alive != (k*0x1p-24f < probability)) {
            fprintf(stderr, "roulette %a disagrees at grid index %u\n", largest, k);
            return 1;
        }
        if (alive) {
            float q = cutoff;
            if (p.T[0] != (largest*0.5f)/q || p.T[3] != largest/q) return 1;
            ++kept;
        }
    }
    printf("roulette %a kept %u of 16777216 draws\n", largest, kept);
    if (kept) {
        double mean = (double)kept*0x1p-24*(largest/probability);
        if (fabs(mean-largest) > 0x1p-24*largest + 0x1p-150) return 1;
    }
    return kept != expected;
}

int main(void) {
    if (roulette_grid(0, 0) || roulette_grid(3*0x1p-25f, 2) ||
        roulette_grid(0.75f, 12582912) || roulette_grid(1, 15938355)) return 1;
    float cmf[3*SPT_NB], xyz[3] = {0}, bands[SPT_NBANDS] = {0};
    for (int i = 0; i < 3*SPT_NB; ++i) cmf[i] = 0.5f;
    float wavelengths[4] = {502.5f, 502.5f, 502.5f, 502.5f};
    volatile float coat = 0.125f, through = 0.5f, spec = 0.125f, glass = 0.125f, cosine = 0.125f;
    float f = through*(spec+glass)+coat+cosine;
    float t = f/0.5f;
    t *= 0.25f/0.5f;
    float radiance[4] = {t*2, 0, -1, 0};
    spt_accum(cmf, xyz, bands, wavelengths, radiance);
    if (t != 0.375f || xyz[0] != 37.5f || bands[24] != 15) return 1;
    radiance[1] = radiance[0];
    spt_accum(cmf, xyz, bands, wavelengths, radiance);
    for (int i = 0; i < 3; ++i) if (xyz[i] != 112.5f) return 1;
    for (int i = 0; i < SPT_NBANDS; ++i) if (bands[i] != (i == 24 ? 45 : 0)) return 1;
    wavelengths[0] = 507.5f;
    radiance[1] = 0;
    spt_accum(cmf, xyz, bands, wavelengths, radiance);
    if (xyz[0] != 150 || bands[24] != 45 || bands[25] != 15) return 1;
    puts("spectral pixel: two bounces, repeated band and nonpositive lanes passed");
    return 0;
}
