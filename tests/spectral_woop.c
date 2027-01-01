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

// Exact on the test grid. The y plane is the second operand in the x/y
// reduction. If that plane is unordered, the next reduction discards x.
static int clipped_box(const lrt_ray *r, const float lo[3], const float hi[3], int robust) {
    float a = r->tmin, b = r->tmax;
    for (int j = 0; j < 3; ++j) {
        int skip_lo = robust && !j && !r->dir[1] && r->org[1] == lo[1];
        int skip_hi = robust && !j && !r->dir[1] && r->org[1] == hi[1];
        if (!r->dir[j]) {
            if ((!skip_lo && r->org[j] < lo[j]) || (!skip_hi && r->org[j] > hi[j]))
                return 0;
        } else {
            float x = (lo[j]-r->org[j])/r->dir[j];
            float y = (hi[j]-r->org[j])/r->dir[j];
            if (!skip_lo) a = fmaxf(a,fminf(x,y));
            if (!skip_hi) b = fminf(b,fmaxf(x,y));
        }
    }
    return a <= b;
}

int check_parallel_boxes(void) {
    const float dir[] = {0.f,-0.f,1.f,-1.f};
    const float pos[] = {-1.f,0.f,.5f,1.f,2.f};
    _Alignas(16) lrt_bvh4_node n = {0};
    // Unit box and a zero-width slab on each of the three axes.
    for (int i = 0; i < 4; ++i) {
        n.hi_x[i] = i != 1;
        n.hi_y[i] = i != 2;
        n.hi_z[i] = i != 3;
    }
    int count = 0, extra = 0;
    for (int d = 0; d < 64; ++d) for (int p = 0; p < 125; ++p) {
        lrt_ray r = { .tmax = 4 };
        for (int j = 0, k = p; j < 3; ++j, k /= 5) {
            r.dir[j] = dir[(d >> (2*j)) & 3];
            r.org[j] = pos[k%5];
        }
        if (!r.dir[0] && !r.dir[1] && !r.dir[2]) continue;
        tri_ray_ctx rc;
        tri_ray_setup(&r,&rc);
        int mask = 0;
        float near[4];
        for (int i = 0; i < 4; ++i) {
            float lo[] = {0,0,0}, hi[] = {n.hi_x[i],n.hi_y[i],n.hi_z[i]};
            int hit = tri_slab_scalar(n.lo_x,n.lo_y,n.lo_z,n.hi_x,n.hi_y,n.hi_z,i,
                                      &rc,r.tmax,near+i);
            int exact = clipped_box(&r,lo,hi,0);
            if (hit != clipped_box(&r,lo,hi,1) || (exact && !hit)) {
                fprintf(stderr,"slab mismatch direction=%d position=%d box=%d\n",d,p,i);
                return 1;
            }
            mask |= hit << i;
            extra += hit && !exact;
            ++count;
        }
#if defined(__SSE4_1__) && !defined(LRT_TRI_FORCE_SCALAR)
        tri_sse_ctx sc;
        tri_sse_setup(&rc,&sc);
        _Alignas(16) float entry[4];
        int m = tri_bvh4_slab_sse(&n,&sc,_mm_set1_ps(r.tmax),entry);
        if (mask != m || memcmp(entry,near,sizeof near)) {
            fprintf(stderr,"SSE slab mismatch direction=%d position=%d\n",d,p);
            return 1;
        }
#else
        (void)mask;
#endif
    }
    printf("slabs: %d box decisions, %d conservative extra visits, no misses\n",count,extra);
    return !extra;
}

// Force all four boxes to intersect. Slot three continues the chain, so
// the SSE traversal accumulates three pending leaves per level.
int check_shadow_stack(void) {
    _Static_assert(TRI_MAX_DEPTH == 96 && TRI_STACK_SIZE >= 289, "BVH4 stack bound");
    float vertices[] = {0,0,1, 1,0,1, 0,1,1};
    lrt_tri_build_options opt = {LRT_TRI_BUILD_DEFAULT,LRT_TRI_LAYOUT_BVH4,4,1};
    lrt_tri_scene *built = lrt_tri_scene_build(vertices,1,&opt,NULL);
    if (!built) return 1;
    lrt_ray ray = {.org={.25f,.25f,0}, .dir={0,0,1}, .tmax=2};
    lrt_tri_scene scene = *built;
    _Alignas(64) lrt_bvh4_node nodes[96] = {0};
    scene.nodes4 = nodes;
    scene.node_count = 96;
    scene.root = 0;
    uint32_t *terminal[289];
    int count = 0;
    for (int i = 0; i < 96; ++i) {
        nodes[i].nchildren = 4;
        for (int j = 0; j < 4; ++j) {
            nodes[i].hi_x[j] = nodes[i].hi_y[j] = nodes[i].hi_z[j] = 1;
            if (j == 3 && i < 95) nodes[i].child[j] = TRI_MAKE_NODE_REF(i+1);
            else {
                terminal[count++] = &nodes[i].child[j];
                nodes[i].child[j] = TRI_MAKE_LEAF_REF(0,0);
            }
        }
    }
    int failed = !TRI_REF_IS_LEAF(built->root) || count != 289 ||
                 lrt_tri_occluded1(&scene,&ray);
    for (int k = 0; !failed && k < count; ++k) {
        *terminal[k] = built->root;
        failed = !lrt_tri_occluded1(&scene,&ray);
        *terminal[k] = TRI_MAKE_LEAF_REF(0,0);
    }
    lrt_tri_scene_free(built);
    if (failed) fprintf(stderr,"depth-96 shadow traversal failed\n");
    else printf("depth-96 shadow traversal passed all %d sole-hit positions and miss\n",count);
    return failed;
}

// Validate the default Woop layout separately from LightRT's MT dump checker.
// Walk from the root so an unreachable block cannot hide a missing input ID.
typedef struct {
    const lrt_tri_scene *scene;
    const float *vertices;
    uint32_t next_node, next_block, depth, seen[128];
} shadow_builder;

static int check_ref(shadow_builder *b, uint32_t ref, uint32_t depth) {
    const lrt_tri_scene *s = b->scene;
    if (depth > TRI_MAX_DEPTH) return 1;
    if (depth > b->depth) b->depth = depth;
    if (!TRI_REF_IS_LEAF(ref)) {
        uint32_t i = TRI_REF_NODE(ref);
        if (i != b->next_node || i >= s->node_count) return 1;
        ++b->next_node;
        const lrt_bvh4_node *node = &s->nodes4[i];
        if (node->nchildren < 2 || node->nchildren > 4) return 1;
        for (uint32_t j = 0; j < node->nchildren; ++j)
            if (check_ref(b,node->child[j],depth+1)) return 1;
        return 0;
    }
    uint32_t n = TRI_REF_NBLOCKS(ref);
    if (!n || TRI_REF_BLOCK(ref) != b->next_block || n > s->block_count-b->next_block)
        return 1;
    for (uint32_t j = 0; j < n; ++j) {
        const float *block = s->wblk + 40*b->next_block++;
        for (int lane = 0; lane < 4; ++lane) {
            uint32_t id;
            memcpy(&id,block+36+lane,sizeof id);
            if (id == LRT_TRI_NO_HIT) continue;
            if (id >= 128) return 1;
            ++b->seen[id];
            for (int k = 0; k < 9; ++k)
                if (memcmp(block+4*k+lane,b->vertices+9*id+k,sizeof(float))) return 1;
        }
    }
    return 0;
}

int check_shadow_builder(const lrt_tri_scene *s, const float *vertices, lrt_tri_quality quality) {
    shadow_builder b = {.scene=s, .vertices=vertices};
    if (s->layout != 4 || !s->wblk || check_ref(&b,s->root,0) ||
        b.next_node != s->node_count || b.next_block != s->block_count ||
        b.depth != s->stats.max_depth) return 1;
    for (int i = 0; i < 128; ++i)
        if (!b.seen[i] || (quality != LRT_TRI_BUILD_HQ && b.seen[i] != 1)) return 1;
    printf("builder %d: 128 input IDs and vertices verified, depth %u, stack bound %u\n",
           quality,b.depth,1+3*b.depth);
    return 0;
}
