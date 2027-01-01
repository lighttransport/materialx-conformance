// Replay the extracted MaterialX upload block and production CPU shadow traversal.
#include "lightrt_c_vk.h"
#include "lightrt_c_tri.h"
#include <stdio.h>
#include <string.h>

_Static_assert(LRT_VK_MATERIAL_PATH_SPECTRAL_SCENE_FLOATS == 802, "scene ABI");

static int upload(const lrt_vk_material_path_desc *d, float out[802]) {
    float scene_table[LRT_VK_MATERIAL_PATH_SPECTRAL_SCENE_FLOATS];
    size_t sizes[12] = {0};
    const void *data[12] = {0};
#include "scene_upload.inc"
    if (sizes[11] != 802*sizeof(float) || data[11] != scene_table) return 1;
    memcpy(out, data[11], sizes[11]);
    return 0;
}

static int tables(void) {
    float cdf[402], light[401], out[802];
    for (int i = 0; i < 402; ++i) cdf[i] = (i/400.f)*(i/400.f);
    for (int i = 0; i < 401; ++i) light[i] = i+1.f;
    for (unsigned mask = 0; mask < 4; ++mask)
    for (unsigned nc = 400; nc <= 402; ++nc)
    for (unsigned nl = 399; nl <= 401; ++nl) {
        lrt_vk_material_path_desc d = {0};
        d.wl_cdf = mask & 1 ? cdf : NULL;
        d.illuminant = mask & 2 ? light : NULL;
        d.nwl_cdf = nc;
        d.nilluminant = nl;
        int use_cdf = (mask & 1) && nc >= 401;
        int use_light = (mask & 2) && nl >= 400;
        if (upload(&d, out) || out[801] != use_light) return 1;
        for (int i = 0; i <= 400; ++i)
            if (out[i] != (use_cdf ? cdf[i] : (float)(i/400.0))) return 1;
        for (int i = 0; i < 400; ++i)
            if (out[401+i] != (use_light ? light[i] : 0.f)) return 1;
    }
    puts("scene upload: 36 pointer and length combinations passed");
    return 0;
}

// Two layers of 64 right triangles. Use dyadic samples away from edges
// and endpoints. The oracle uses integer barycentric numerators.
static int shadows(lrt_tri_quality quality) {
    float vertices[128*9];
    for (int i = 0; i < 128; ++i) {
        float x = i%8, y = (i/8)%8, z = i/64 ? 3 : 1;
        float v[] = {x,y,z, x+1,y,z, x,y+1,z};
        memcpy(vertices+9*i,v,sizeof v);
    }
    lrt_tri_build_options opt = {quality,LRT_TRI_LAYOUT_BVH4,4,1};
    lrt_tri_scene *scene = lrt_tri_scene_build(vertices,128,&opt,NULL);
    if (!scene) return 1;
    int failed = 0;
    for (int k = 0; k < 5; ++k)
    for (int reverse = 0; reverse < 2; ++reverse)
    for (int y = 0; y < 64; ++y) {
        lrt_ray rays[64];
        uint8_t occ[64];
        for (int x = 0; x < 64; ++x)
            rays[x] = (lrt_ray){{(2*x+1)/16.f,(4*y+1)/32.f,reverse ? 4 : 0},
                k == 4 ? 2 : 0, {0,0,reverse ? -1 : 1}, k == 4 ? 3.5f : k+0.5f};
        lrt_tri_occluded1N(scene,rays,occ,64,LRT_TRI_BATCH_INCOHERENT);
        for (int x = 0; x < 64; ++x) {
            int expected = k > 0 && 4*(x%8)+2+4*(y%8)+1 < 32;
            if (!!occ[x] != expected || !!lrt_tri_occluded1(scene,&rays[x]) != expected)
                ++failed;
        }
    }
    lrt_tri_scene_free(scene);
    printf("shadow build %d: %d mismatches on 40960 rays (single and batch)\n",quality,failed);
    return failed != 0;
}

int main(void) {
    return tables() || shadows(LRT_TRI_BUILD_FAST) || shadows(LRT_TRI_BUILD_DEFAULT)
        || shadows(LRT_TRI_BUILD_HQ);
}
