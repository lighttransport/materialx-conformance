// Compile the renderer once in this translation unit so the probe calls
// the actual internal scalar and SSE4.1 functions with identical inputs.
#include "lightrt_c_tri.c"
#include <stdio.h>

#if defined(__SSE4_1__) && !defined(LRT_TRI_FORCE_SCALAR)
static float sample_coord(uint32_t *state) {
    *state = *state * 1664525u + 1013904223u;
    return ((int)(*state >> 8) - 8388608) * 0x1p-21f;
}

int check_woop(void) {
    uint32_t state = 17, masks = 0;
    unsigned hits = 0, ties = 0;
    for (int n = 0; n < 65536; ++n) {
        lrt_ray ray = { .tmin = 0, .tmax = 10 };
        for (int j = 0; j < 3; ++j) {
            ray.org[j] = sample_coord(&state);
            ray.dir[j] = sample_coord(&state);
        }
        if (n % 8 == 0) ray.dir[n%3] = -0.f;
        if (n % 8 == 1) ray.dir[0] = ray.dir[1] = ray.dir[2] = 1;
        float p[4][9], wb[36], ts[4], us[4], vs[4];
        uint32_t ids[4];
        int expected = 0;
        float best = ray.tmax;
        int winner = -1;
        for (int i = 0; i < 4; ++i) {
            ids[i] = n & (1 << i) ? 100-i : LRT_TRI_NO_HIT;
            for (int j = 0; j < 9; ++j) {
                float f = sample_coord(&state);
                if (n % 7 == 0 && i > 0) f = p[0][j];
                if (n % 11 == 0 && j >= 6) f = p[i][j-3];
                wb[4*j+i] = p[i][j] = f;
            }
            if (ids[i] == LRT_TRI_NO_HIT ||
                !tri_woop_one(ray.org,ray.dir,p[i],p[i]+3,p[i]+6,ray.tmin,ray.tmax,
                              &ts[i],&us[i],&vs[i])) continue;
            expected |= 1 << i;
            ++hits;
            if (ts[i] == best) ++ties;
            if (ts[i] < best) { best = ts[i]; winner = i; }
        }
        masks |= 1u << expected;
        tri_ray_ctx rc;
        tri_ray_setup(&ray,&rc);
        tri_woop4_ctx w;
        tri_woop4_setup(&rc,&w);
        __m128 t,u,v,d;
        int mask = tri_woop4_lanes(wb,ids,&w,ray.tmax,&t,&u,&v,&d);
        if (mask != expected || tri_woop4_block_occ(wb,ids,&w,ray.tmax) != !!expected)
            goto mismatch;
        float T[4], U[4], V[4], D[4];
        _mm_storeu_ps(T,t); _mm_storeu_ps(U,u); _mm_storeu_ps(V,v); _mm_storeu_ps(D,d);
        for (int i = 0; i < 4; ++i) if (mask & (1 << i)) {
            float a = U[i]/D[i], b = V[i]/D[i];
            if (memcmp(T+i,ts+i,sizeof a) || memcmp(&a,us+i,sizeof a) ||
                memcmp(&b,vs+i,sizeof b)) goto mismatch;
        }
        float bt = ray.tmax, bu = 0, bv = 0;
        uint32_t id = LRT_TRI_NO_HIT;
        tri_woop4_block(wb,ids,&w,&bt,&bu,&bv,&id);
        if (bt != best || id != (winner < 0 ? LRT_TRI_NO_HIT : ids[winner])) goto mismatch;
        continue;
mismatch:
        fprintf(stderr,"Woop packet %d mask %x expected %x\n",n,mask,expected);
        return 1;
    }
    printf("Woop: 65536 packets, %u accepted lanes, %u ties, mask coverage %04x\n",
           hits,ties,masks);
    return !ties || masks != 0xffff;
}
#else
int check_woop(void) { return 0; }
#endif
