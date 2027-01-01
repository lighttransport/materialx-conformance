// Replay LightBsdfFilmPath.pixel_replay through LightRT's CPU accumulator.
#include "spt_kernel.h"
#include <stdio.h>
#include <string.h>

_Static_assert(SPT_NLAMBDA == 4 && SPT_NBANDS == 80, "spectral grid changed");

// Replay the four-lane decision at every grid point produced by spt_rnd.
static int roulette_grid(float largest, float cap, unsigned expected) {
    // Independent integer counts give the divisor at each threshold.
    float cutoff = fminf(largest, cap);
    float probability = rr_grid_probability(cutoff);
    if (probability != expected*0x1p-24f) return 1;
    unsigned kept = 0;
    double sum = 0;
    for (unsigned k = 0; k < (1u << 24); ++k) {
        SptPath p = {0};
        p.T[0] = largest*0.5f;
        p.T[3] = largest;
        int alive = spt_roulette(&p, k*0x1p-24f, cap);
        if (alive != (k < expected) || alive != (k*0x1p-24f < probability)) {
            fprintf(stderr, "roulette %a disagrees at grid index %u\n", largest, k);
            return 1;
        }
        if (alive) {
            float q = expected*0x1p-24f;
            if (p.T[0] != (largest*0.5f)/q || p.T[3] != largest/q) return 1;
            sum += p.T[3];
            ++kept;
        }
    }
    printf("roulette %a cap %a kept %u of 16777216 draws\n", largest, cap, kept);
    if (kept) {
        double mean = sum*0x1p-24;
        if (fabs(mean-largest) > 0x1p-24*largest + 0x1p-150) return 1;
    }
    return kept != expected;
}

static int band_grid(const float *cmf) {
    float ramp[3*SPT_NB];
    for (int i = 0; i < 3*SPT_NB; ++i) ramp[i] = (float)(i/3);
    float bands[80] = {0}, w[4] = {0}, L[4] = {1};
    for (uint32_t bits = 0x43be0000; bits <= 0x44430000; ++bits) {
        memcpy(w, &bits, sizeof(bits));
        float interp[3];
        spt_cmf(ramp, w[0], interp);
        for (int c = 0; c < 3; ++c)
            if (!(fabs(interp[c] - ((double)w[0]-380)/5) <= 2e-5)) return 1;
        int b = (int)(((double)w[0]-380)/5);
        if (b == 80) b = 79;
        float xyz[3] = {0};
        spt_accum(cmf, xyz, bands, w, L);
        if (bands[b] != 20 || xyz[0] != 50) return 1;
        spt_splat(cmf, xyz, bands, w, L);
        if (bands[b] != 40 || xyz[0] != 100) return 1;
        bands[b] = 0;
    }
    puts("camera and light bands: all 8716289 binary32 wavelengths passed");
    return 0;
}

static int shadow_resolve(const float *cmf) {
    SptKScene scene = {0};
    scene.cmf = cmf;
    scene.spp = 1;
    scene.max_depth = 2;
    const uint32_t flags[] = {0, 1, UINT32_MAX};
    for (int v = 0; v < 3; ++v) for (int b = 0; b < 3; ++b) {
        SptPath path = {0};
        path.alive = 1;
        path.lam[0] = 780;
        SptRay ray = {0};
        SptShadow shadow = {0};
        shadow.valid = flags[v];
        shadow.L[0] = 2;
        float xyz[3] = {1,2,3}, bands[80] = {0};
        if (!spt_k_resolve(&scene,0,&path,&ray,&shadow,flags[b],xyz,bands)) return 1;
        int visible = v && !b;
        for (int c = 0; c < 3; ++c)
            if (xyz[c] != 1+c+100*visible) return 1;
        for (int i = 0; i < 80; ++i)
            if (bands[i] != (i == 79 ? 40*visible : 0)) return 1;
    }
    puts("shadow resolve: all nine flag pairs passed");
    return 0;
}

static int scatter_path(void) {
    SptPath p = {0};
    p.T[0] = 1;
    long double ref = 1, peak = 0;
    const float weight = 0.75f-0x1p-12f;
    for (int i = 1; i <= 4096; ++i) {
        p.T[0] *= weight;
        p.T[3] = 0.75f;
        if (!spt_roulette(&p, 0.5f, 0.95f)) return 1;
        ref *= (long double)weight/0.75L;
        long double error = fabsl(p.T[0]-ref);
        if (error > peak) peak = error;
        if (error > i*3*(0x1p-24L+0x1p-150L)) return 1;
    }
    printf("4096 scattering steps: peak absolute error %.9Lg\n", peak);
    return 0;
}

// Exercise both premature wraps through the camera and the full grid
// through the shared camera, view and particle sampler.
static int third_wrap(void) {
    SptKScene s = {0};
    SptRay r = {0};
    SptPath p = {0};
    const uint32_t pixels[] = {0, 7285443, 21226065};
    s.w = 8192;
    s.h = 4096;
    s.cam.fwd[2] = 1;
    s.lb = 1;
    for (int j = 1; j <= 2; ++j) {
        unsigned k = j == 1 ? 11184810 : 5592405;
        if (spt_rnd(pixels[j], 0, 0, 0, 0) != k*0x1p-24f) return 1;
        spt_start_path(&s, pixels[j], &p, &r);
        if (p.lam[j] != 780 || p.T[j] != 4.0f/3.0f || p.T[3] != 0) return 1;
        if (spt_third_nm((k+1)*0x1p-24f, j) != 380) return 1;
    }
    unsigned changed = 0;
    for (unsigned k = 0; k < (1u<<24); ++k) {
        for (unsigned j = 0; j < 3; ++j) {
            unsigned phase = (3*k + (j<<24)) % (3u<<24);
            double ideal = 380 + 400.0*phase/(3u<<24);
            float hero = k*0x1p-24f, x = hero + j/3.0f;
            float nm = spt_third_nm(hero, j);
            if (!(fabs(nm-ideal) <= 0.0002 && nm >= 380 && nm <= 780)) return 1;
            changed += nm != 380 + 400*(x-floorf(x));
        }
    }
    if (changed != 2) return 1;
    printf("three-lane grid: %u corrected wavelengths\n", changed);
    printf("thirds: %u sampled wavelengths passed\n", 3u * (1u << 24));
    return 0;
}

// The fixed pixel and pass leave only the low 16 seed bits in spt_rnd.
// Visit every reachable stratum, using integer phase to classify the seam.
static int gather_grid(void) {
    const uint64_t grid = 1u << 24;
    SptKScene s = {0};
    s.w = s.h = 1;
    s.ncast = 1;  // Gathering requires at least one caster.
    s.gather = 1;
    double worst = 0;
    uint64_t samples = 0;
    unsigned near = 0;
    for (s.seed = 0; s.seed < 65536; ++s.seed) {
        uint64_t k = spt_hash4(0, SPT_VIEW_PASS ^ (s.seed << 16), 0, 0) >> 8;
        for (unsigned n = 16; n <= 64; ++n) {
            s.caustics = n;
            uint64_t turn = 3*n*grid;
            for (unsigned i = 0; i < n; ++i) {
                spt_light_iteration(&s, i);
                if (s.iters != n || !(s.hero >= 0 && s.hero < 1)) return 1;
                for (unsigned j = 0; j < 3; ++j) {
                    uint64_t phase = 3*(i*grid+k) + j*n*grid;
                    // gather_error requires |phase/turn - 1| > 1/4000000.
                    // Both positive products fit in 64 bits (turn <= 3*64*2^24).
                    uint64_t gap = phase < turn ? turn-phase : phase-turn;
                    if (gap*4000000 <= turn) {
                        // These draw indices and stratum formula are checked
                        // by gather_near_error for both contraction modes.
                        if ((k != 5592654 && k != 11184838 && k != 5592532 &&
                             k != 5592334 && k != 16777062) || i != (n*(3-j)-1)/3) {
                            fprintf(stderr, "uncovered gather seed %u stratum %u/%u lane %u\n",
                                    s.seed, i, n, j);
                            return 1;
                        }
                        ++near;
                    }
                    double ideal = 380 + 400.0*(phase % turn)/turn;
                    double error = fabs(spt_third_nm(s.hero, j)-ideal);
                    if (!(error <= 0.0002)) {
                        fprintf(stderr, "gather seed %u stratum %u/%u lane %u error %g\n",
                                s.seed, i, n, j, error);
                        return 1;
                    }
                    if (error > worst) worst = error;
                    ++samples;
                }
            }
        }
    }
    if (near != 136 || samples != 385351680) return 1;
    printf("gather: %llu reachable lane samples (136 near seam), worst %.9g nm\n",
           (unsigned long long)samples, worst);
    return 0;
}

int main(void) {
    if (gather_grid()) return 1;
    if (third_wrap()) return 1;
    if (roulette_grid(0, 0.95f, 0) || roulette_grid(3*0x1p-25f, 0.95f, 2) ||
        roulette_grid(0.75f, 0.95f, 12582912) || roulette_grid(1, 0.95f, 15938355) ||
        roulette_grid(0x1.fffffep-1f, 1, 16777215) || roulette_grid(1, 1, 16777216) ||
        roulette_grid(2, 1, 16777216)) return 1;
    float cmf[3*SPT_NB], xyz[3] = {0}, bands[SPT_NBANDS] = {0};
    for (int i = 0; i < 3*SPT_NB; ++i) cmf[i] = 0.5f;
    if (band_grid(cmf) || shadow_resolve(cmf) || scatter_path()) return 1;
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
