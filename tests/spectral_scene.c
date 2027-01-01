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

int check_shadow_builder(const lrt_tri_scene *, const float *, lrt_tri_quality);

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
    if (check_shadow_builder(scene,vertices,quality)) {
        fprintf(stderr,"invalid BVH4 builder output for quality %d\n",quality);
        lrt_tri_scene_free(scene);
        return 1;
    }
    int failed = 0;
    for (int slope = -1; slope <= 1; ++slope)
    for (int k = 0; k < 5; ++k)
    for (int reverse = 0; reverse < 2; ++reverse)
    for (int y = 0; y < 64; ++y) {
        lrt_ray rays[64];
        uint8_t occ[64];
        lrt_hit batch[64];
        for (int x = 0; x < 64; ++x)
            rays[x] = (lrt_ray){{(2*x+1)/16.f,(4*y+1)/32.f,reverse ? 4 : 0},
                k == 4 ? 2 : 0, {slope*.375f,-slope*.625f,reverse ? -1 : 1}, k == 4 ? 3.5f : k+0.5f};
        lrt_tri_occluded1N(scene,rays,occ,64,LRT_TRI_BATCH_INCOHERENT);
        lrt_tri_intersect1N(scene,rays,batch,64,LRT_TRI_BATCH_INCOHERENT);
        for (int x = 0; x < 64; ++x) {
            uint32_t ids[2];
            int distances[2], count = 0;
            for (int t = 1; t <= 3; t += 2) {
                if (t < rays[x].tmin || t >= rays[x].tmax) continue;
                int u = 4*x+2+12*slope*t, v = 4*y+1-20*slope*t;
                if (u >= 0 && u < 256 && v >= 0 && v < 256 && u%32 + v%32 < 32) {
                    int layer = reverse ? t == 1 : t == 3;
                    ids[count] = 64*layer + 8*(v/32) + u/32;
                    distances[count++] = t;
                }
            }
            lrt_hit first, multi[2];
            int expected = count != 0;
            int hit = lrt_tri_intersect1(scene,&rays[x],&first);
            size_t n = lrt_tri_intersect_n(scene,&rays[x],multi,2);
            int bad = n != (size_t)count || !!hit != expected ||
                (batch[x].prim_id != LRT_TRI_NO_HIT) != expected;
            if (!bad && expected) {
                bad = first.prim_id != ids[0] || first.t != distances[0] ||
                      batch[x].prim_id != ids[0] || batch[x].t != distances[0];
                for (int j = 0; j < count; ++j)
                    bad |= multi[j].prim_id != ids[j] || multi[j].t != distances[j];
            }
            if (bad || !!occ[x] != expected || !!lrt_tri_occluded1(scene,&rays[x]) != expected)
                ++failed;
        }
    }
    lrt_tri_scene_free(scene);
    printf("shadow build %d: %d mismatches on 122880 rays (shadow, closest and multi-hit)\n",quality,failed);
    return failed != 0;
}

// Hit at t=1. Exercise all axis permutations, winding and direction signs,
// including ties in the dominant component and the two segment endpoints.
static int endpoints(void) {
    const float xy[][2] = {{.25f,.25f},{0,0},{1,0},{.5f,.5f},{0,.5f},
                           {.5f,0},{.75f,.5f},{-.25f,.5f}};
    const float limits[][2] = {{0,2},{1,2},{0,1},{0,0x1.000002p0f},
                               {0x1.000002p0f,2},{0,0x1.fffffep-1f}};
    int count = 0;
    for (int z = 0; z < 3; ++z) for (int flip = 0; flip < 2; ++flip) {
        int x = (z+1)%3, y = (z+2)%3;
        float v[9] = {0};
        v[3+(flip ? y : x)] = v[6+(flip ? x : y)] = 1;
        lrt_tri_scene *scene = lrt_tri_scene_build(v,1,NULL,NULL);
        if (!scene) return 1;
        for (int sign = -1; sign <= 1; sign += 2)
        for (int tilt = 0; tilt < 3; ++tilt)
        for (int p = 0; p < 8; ++p) for (int k = 0; k < 6; ++k) {
            lrt_ray r = {0};
            r.dir[z] = sign;
            r.dir[x] = tilt*0.5f;
            r.dir[y] = tilt ? -0.5f : -0.f;
            r.org[z] = -sign;
            r.org[x] = xy[p][0]-r.dir[x];
            r.org[y] = xy[p][1]-r.dir[y];
            r.tmin = limits[k][0];
            r.tmax = limits[k][1];
            int expected = p < 6 && r.tmin <= 1 && 1 < r.tmax;
            if (!!lrt_tri_occluded1(scene,&r) != expected) {
                fprintf(stderr,"endpoint mismatch axis=%d flip=%d sign=%d tilt=%d point=%d limit=%d\n",
                        z,flip,sign,tilt,p,k);
                lrt_tri_scene_free(scene);
                return 1;
            }
            ++count;
        }
        lrt_tri_scene_free(scene);
    }
    printf("triangle edges and segment endpoints: %d rays passed\n",count);
    return 0;
}

// LightBsdfWoop32.far_tie. All inputs are exactly representable.
// One predecessor step in the translated coordinate restores the hit.
static int far_tie(void) {
    const lrt_ray r = {{.25f,.25f,-1},0,{0,0,1},1};
    for (int i = 1; i <= 2; ++i) {
        float z = -i*0x1p-25f;
        float v[] = {0,0,z, 1,0,z, 0,1,z};
        lrt_tri_scene *scene = lrt_tri_scene_build(v,1,NULL,NULL);
        if (!scene) return 1;
        int blocked = lrt_tri_occluded1(scene,&r);
        // Both depths are strictly inside the segment in binary64.
        lrt_ray_hp precise = {{.25,.25,-1}, {0,0,1}, 0, 1};
        lrt_hit_hp hit;
        int found = lrt_tri_intersect1_hp(scene,&precise,&hit);
        lrt_tri_scene_free(scene);
        if (!found || hit.prim_id != 0 || hit.t != 1.0+(double)z ||
            !(hit.t < r.tmax) || !!blocked != (i == 2)) return 1;
    }
    puts("open far endpoint: binary32 miss and adjacent hit, both hits in binary64");
    return 0;
}

int check_woop(void);
int check_parallel_boxes(void);
int check_shadow_stack(void);

int main(void) {
    return tables() || check_shadow_stack() || check_parallel_boxes() || check_woop() || far_tie() || endpoints() || shadows(LRT_TRI_BUILD_FAST) || shadows(LRT_TRI_BUILD_DEFAULT)
        || shadows(LRT_TRI_BUILD_HQ);
}
