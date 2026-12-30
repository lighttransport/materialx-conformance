// Replay LightBsdfFilmPath.pixel_replay through LightRT's CPU accumulator.
#include "spt_kernel.h"
#include <stdio.h>

_Static_assert(SPT_NLAMBDA == 4 && SPT_NBANDS == 80, "spectral grid changed");

int main(void) {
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
