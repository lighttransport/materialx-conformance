// Compile the host oracle with -ffp-contract=off, including for GPU probes.
#include "lightbsdf.h"
#include <stdio.h>

#if defined(__SIZEOF_INT128__)
enum { pairs = 4096, angles = 9, count = pairs*angles };
static float inputs[count][4];
#ifdef FILM_GPU
static float results[count][4];
int dispatch(const float in[][4], float out[][4], int rows);
#endif

// Each sum can contract either product. On the tangent branch the inner
// subtraction 1-c*c can independently contract too.
static int estimates(float i, float n, float c, float v[6]) {
    if (c <= 0.5f) {
        float d = n-i, s = n+i, p = i*c;
        v[0] = d*s+p*p;
        v[1] = fmaf(d,s,p*p);
        v[2] = fmaf(p,p,d*s);
        return 3;
    }
    for (int j = 0; j < 2; ++j) {
        float t = j ? fmaf(-c,c,1) : 1-c*c;
        v[3*j]   = n*n-i*i*t;
        v[3*j+1] = fmaf(n,n,-(i*i*t));
        v[3*j+2] = fmaf(-(i*i),t,n*n);
    }
    return 6;
}

static float draw(uint32_t *state) {
    *state = *state*1664525u + 1013904223u;
    return (*state >> 8)*0x1p-24f;
}

#ifdef FILM_GPU
int main(int argc, char **argv) {
    (void)argv;
#else
int main(void) {
#endif
    uint32_t seed = 17;
    for (int j = 0; j < pairs; ++j) {
        float i = 1.25f+1.75f*draw(&seed);
        float n = j%4 ? 1+(i-1)*draw(&seed) : nextafterf(i,0);
        if (n >= i) n = nextafterf(i,0);
        double r = (double)n/i;
        float root = (float)sqrt(1-r*r);
        float c = nextafterf(nextafterf(root,0),0);
        for (int k = 0; k < angles; ++k) {
            float *row = inputs[j*angles+k];
            row[0] = i;
            row[1] = n;
            // Straddle the critical angle, then the fallback cutoff.
            row[2] = k < 5 ? c : (float)sqrt(1-r*r+(k == 5 ? 9e-6 : k == 6 ? 1.1e-5 :
                                                   k == 7 ? 1e-5 : 2e-5)/((double)i*i));
            c = nextafterf(c,1);
        }
    }
#ifdef FILM_GPU
    if (!dispatch(inputs,results,count)) return 2;
    unsigned masks[] = {7,63};
#endif
    int errors = 0, bypass = 0, fused = 0, total = 0;
    for (int j = 0; j < count; ++j) {
        float i = inputs[j][0], n = inputs[j][1], c = inputs[j][2], v[6];
        __int128 a = i*0x1p23f, b = n*0x1p23f, x = c*0x1p36f;
        double q = ldexp((double)((a*x)*(a*x)-((a*a-b*b)<<72)), -118);
        int modes = estimates(i,n,c,v);
#ifdef FILM_GPU
        unsigned matches = 0;
#endif
        for (int m = 0; m < modes; ++m) {
            ++total;
            float got = lb_critical_q2(i,n,c,v[m]);
            int skip = fabsf(v[m]) >= 0.00001f;
            bypass += skip;
            fused += v[m] != v[0];
            errors += (v[m] > 0) != (q > 0);
            if (!(fabs(v[m]-q) <= 9e-6) || (got > 0) != (q > 0) || (got < 0) != (q < 0)
                || !(skip ? got == v[m] : fabs(got-q) <= 8.35e-7*fabs(q))) {
                fprintf(stderr,"row %d mode %d estimate %a corrected %a expected %a\n",j,m,v[m],got,q);
                return 1;
            }
#ifdef FILM_GPU
            if (v[m] == results[j][0] && got == results[j][1]) matches |= 1u << m;
#endif
        }
#ifdef FILM_GPU
        if (!matches) {
            fprintf(stderr,"unmodeled GPU row %d estimate %a corrected %a\n",j,results[j][0],results[j][1]);
            return 1;
        }
        masks[c > 0.5f] &= matches;
#endif
    }
#ifdef FILM_GPU
    printf("common GPU mode masks: grazing %#x tangent %#x\n",masks[0],masks[1]);
    if (argc > 1 && !(masks[0] & masks[1] & 1)) {
        fprintf(stderr,"expected separate rounding on both branches\n");
        return 1;
    }
#endif
    printf("%d inputs, %d estimates, %d changed by fusion, %d bypasses, %d uncorrected sign errors\n",
           count,total,fused,bypass,errors);
    return !errors || !bypass || !fused;
}
#elif defined(FILM_GPU)
#error GPU oracle requires a host compiler with 128-bit integers
#else
int main(void) { puts("contraction sweep requires 128-bit integers"); return 0; }
#endif
