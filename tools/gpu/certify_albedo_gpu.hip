// GPU (HIP) certified bounds of the single-scatter rough-dielectric interface albedo
//   E(mu, alpha, eta) = int_VNDF [ F G2/G1 (reflection) + (1-F) G2/G1 (refraction) ] dm
// Same integrand, centred form and enclosure rules as scripts/certify-albedo.py (VNDF map),
// in binary64 interval arithmetic. Each table cell is split into Pm x Pa x Pe parameter
// sub-cells; each sub-cell is integrated over a fixed N x N grid of (u1, u2) boxes; the cell
// upper bound is the max over sub-cells (lower: min).
//
// Rigor (trusted computing base, see doc/validation/certified-albedo.md):
//  * binary64 + - * on the GPU are IEEE correctly rounded; each result is widened by one
//    ulp outward (nextafter). Division and sqrt are widened by two ulps.
//  * sin/cos are widened by 4 ulp + 1e-15 absolute (device libm is not correctly rounded).
//  * Summation: every partial sum is rounded outward (lower sums down, upper sums up).
//  * Compile without fast-math (no -ffast-math, -fno-fast-math, -ffp-contract=off).
//
// Adaptive mode (--adaptive, needs CERT_WITH_TSD): instead of a fixed Pm x Pa split, each
// cell's (mu, alpha) rectangle is refined as a quadtree by LightUSD's tinysubdiv
// (tsd::RefineAdaptive, bilinear) under branch and bound: a sub-cell is split only while it
// is wider than --adapt-tol and can still move the cell's upper bound (its upper exceeds the
// best proven lower bound of the cell maximum, max of sub-cell lowers, by more than the
// tolerance) or, unless --upper-only, the lower bound, and while its last split shrank its
// width below --saturate (0.9) of the parent's (beyond that the u-grid dominates). Each child's enclosure is intersected
// with its parent's (both enclose the child's range), so cell bounds only tighten. The
// partition is checked exactly on the host: every split rectangle's children must be exactly
// its four quadrants (binary64 comparison of the binary32 corner coordinates).
// EXPERIMENTAL --u-adaptive also makes the (u1, u2) integration grid a tsd quadtree per parameter box:
// base --u-base^2 boxes, split while the local enclosure width exceeds --u-tol (widest
// first, --u-budget leaves per box, --u-max-level) and while a split still cuts the width below
// --u-saturate x the parameter part (split by dominant centred-form part; the parameter
// quadtree likewise splits only while its parameter part dominates); the leaves must tile
// [0,1]^2 exactly. On the 2026-11-17 test cells it was faster but looser than the fixed
// 512 grid (cell alpha 8, mu 8 upper: 0.987 vs 0.951), so the fixed grid stays the default.
// --checkpoint F writes finished cells atomically (every cell in adaptive mode, else every
// 64; --checkpoint-every); --resume reloads them if F was written with identical settings.
// --cells-from T.json --min-width W re-certifies only cells of an earlier table wider than W
// and intersects with that table's interval; other cells are copied through.
//
// Throughput: --batch B encloses B cells per launch (grid sub-cells x B) for occupancy; with
// --chunk C each launch covers C/B u-boxes per sub-cell. On the shared RX 9070 XT (21 cells,
// 4x4x2, 512^2): batch 1 / chunk 8192 / 20 ms pause 187 s; batch 16 / chunk 65536 / 5 ms 63 s.
// Results differ only by summation order (all partial sums rounded outward; <= 5e-14 here).
//
// CUDA build (NVIDIA; hip_cuda_compat.h maps the HIP calls):
//   nvcc -O3 --fmad=false -arch=sm_86 -x cu certify_albedo_gpu.hip -x none [-DCERT_WITH_TSD -I$TSD/.. $TSD/tsd-*.cc] \
//     -o certify_albedo_gpu
//
// Build: hipcc -O3 -ffp-contract=off -fno-fast-math --offload-arch=gfx1201 -o certify_albedo_gpu certify_albedo_gpu.hip
// Adaptive build (TSD = LightUSD src/tsd):
//   hipcc -O3 -ffp-contract=off -fno-fast-math --offload-arch=gfx1201 -DCERT_WITH_TSD -I$TSD/.. \
//     -o certify_albedo_gpu certify_albedo_gpu.hip $TSD/tsd-*.cc
#if defined(__CUDACC__)
#include "hip_cuda_compat.h"  // NVIDIA: nvcc --fmad=false -x cu
#else
#include <hip/hip_runtime.h>
#endif
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <unistd.h>
#include <algorithm>
#include <string>
#ifdef CERT_WITH_TSD
#include "tsd/tinysubdiv.hh"
#endif

#define NV 5
#define INF __builtin_inf()

struct I { double lo, hi; };

__device__ __forceinline__ double dn(double x) { return nextafter(x, -INF); }
__device__ __forceinline__ double up(double x) { return nextafter(x, INF); }
__device__ __forceinline__ I ip(double x) { return I{x, x}; }
__device__ __forceinline__ bool nan_(double x) { return x != x; }
__device__ __forceinline__ I fix(I a) {           // NaN -> unbounded
  if (nan_(a.lo)) a.lo = -INF;
  if (nan_(a.hi)) a.hi = INF;
  return a;
}
__device__ __forceinline__ I add(I a, I b) { return fix(I{dn(a.lo + b.lo), up(a.hi + b.hi)}); }
__device__ __forceinline__ I sub(I a, I b) { return fix(I{dn(a.lo - b.hi), up(a.hi - b.lo)}); }
__device__ __forceinline__ I neg(I a) { return I{-a.hi, -a.lo}; }
__device__ __forceinline__ double m0(double x, double y) { return (x == 0.0 || y == 0.0) ? 0.0 : x * y; }
__device__ __forceinline__ I mul(I a, I b) {
  double p0 = m0(a.lo, b.lo), p1 = m0(a.lo, b.hi), p2 = m0(a.hi, b.lo), p3 = m0(a.hi, b.hi);
  double lo = fmin(fmin(p0, p1), fmin(p2, p3)), hi = fmax(fmax(p0, p1), fmax(p2, p3));
  if (nan_(p0) || nan_(p1) || nan_(p2) || nan_(p3)) return I{-INF, INF};
  return I{dn(lo), up(hi)};
}
__device__ __forceinline__ I divi(I a, I b) {
  if (!(b.lo > 0.0 || b.hi < 0.0)) return I{-INF, INF};
  double q0 = a.lo / b.lo, q1 = a.lo / b.hi, q2 = a.hi / b.lo, q3 = a.hi / b.hi;
  if (nan_(q0) || nan_(q1) || nan_(q2) || nan_(q3)) return I{-INF, INF};
  double lo = fmin(fmin(q0, q1), fmin(q2, q3)), hi = fmax(fmax(q0, q1), fmax(q2, q3));
  return I{dn(dn(lo)), up(up(hi))};
}
__device__ __forceinline__ I sqr(I a) {
  double l2 = a.lo * a.lo, h2 = a.hi * a.hi;
  double mn = (a.lo <= 0.0 && a.hi >= 0.0) ? 0.0 : fmin(l2, h2);
  return I{fmax(dn(mn), 0.0), up(fmax(l2, h2))};
}
__device__ __forceinline__ I sqrti(I a) {
  double lo = fmax(a.lo, 0.0), hi = fmax(a.hi, 0.0);
  return I{fmax(dn(dn(sqrt(lo))), 0.0), up(up(sqrt(hi)))};
}
__device__ __forceinline__ I maxc(I a, double c) { return I{fmax(a.lo, c), fmax(a.hi, c)}; }
__device__ __forceinline__ I clampi(I a, double l, double h) {
  return I{fmin(fmax(a.lo, l), h), fmin(fmax(a.hi, l), h)};
}
__device__ __forceinline__ void widen_trig(double &lo, double &hi) {
  double m = fmax(fabs(lo), fabs(hi));
  double e = 4.0 * (up(m) - m) + 1e-15;
  lo = fmax(lo - e, -1.0); hi = fmin(hi + e, 1.0);
}
__device__ I icos(I x) {
  const double PI = 3.141592653589793;
  double a = x.lo, b = x.hi, ca = cos(a), cb = cos(b);
  double lo = fmin(ca, cb), hi = fmax(ca, cb);
  if (a <= PI + 1e-12 && b >= PI - 1e-12) lo = -1.0;
  if (a <= 1e-12 || b >= 2 * PI - 1e-12) hi = 1.0;
  widen_trig(lo, hi);
  return I{lo, hi};
}
__device__ I isin(I x) {
  const double PI = 3.141592653589793;
  double a = x.lo, b = x.hi, sa = sin(a), sb = sin(b);
  double lo = fmin(sa, sb), hi = fmax(sa, sb);
  if (a <= 0.5 * PI + 1e-12 && b >= 0.5 * PI - 1e-12) hi = 1.0;
  if (a <= 1.5 * PI + 1e-12 && b >= 1.5 * PI - 1e-12) lo = -1.0;
  widen_trig(lo, hi);
  return I{lo, hi};
}

// Value + interval (Clarke) gradient in NV variables.
struct D { I v; I g[NV]; };
__device__ __forceinline__ D dconst(I x) { D r; r.v = x; for (int i = 0; i < NV; ++i) r.g[i] = ip(0.0); return r; }
__device__ __forceinline__ D dadd(const D &a, const D &b) { D r; r.v = add(a.v, b.v); for (int i = 0; i < NV; ++i) r.g[i] = add(a.g[i], b.g[i]); return r; }
__device__ __forceinline__ D dsub(const D &a, const D &b) { D r; r.v = sub(a.v, b.v); for (int i = 0; i < NV; ++i) r.g[i] = sub(a.g[i], b.g[i]); return r; }
__device__ __forceinline__ D dneg(const D &a) { D r; r.v = neg(a.v); for (int i = 0; i < NV; ++i) r.g[i] = neg(a.g[i]); return r; }
__device__ __forceinline__ D dmul(const D &a, const D &b) {
  D r; r.v = mul(a.v, b.v);
  for (int i = 0; i < NV; ++i) r.g[i] = add(mul(a.g[i], b.v), mul(a.v, b.g[i]));
  return r;
}
__device__ __forceinline__ D dscale(const D &a, double c) { return dmul(a, dconst(ip(c))); }
__device__ __forceinline__ D ddiv(const D &a, const D &b) {
  D r; r.v = divi(a.v, b.v);
  for (int i = 0; i < NV; ++i) r.g[i] = divi(sub(a.g[i], mul(r.v, b.g[i])), b.v);
  return r;
}
__device__ __forceinline__ D dsqr(const D &a) {
  D r; r.v = sqr(a.v); I t = mul(a.v, ip(2.0));
  for (int i = 0; i < NV; ++i) r.g[i] = mul(t, a.g[i]);
  return r;
}
__device__ __forceinline__ D dsqrt(const D &a) {
  D r; r.v = sqrti(a.v);
  bool ok = a.v.lo > 0.0;
  I two_r = mul(r.v, ip(2.0));
  for (int i = 0; i < NV; ++i) r.g[i] = ok ? divi(a.g[i], two_r) : I{-INF, INF};
  return r;
}
__device__ __forceinline__ D dkink(const D &a, I v, bool inside, bool outside) {
  D r; r.v = v;
  for (int i = 0; i < NV; ++i) {
    I g = a.g[i];
    r.g[i] = inside ? g : (outside ? ip(0.0) : I{fmin(g.lo, 0.0), fmax(g.hi, 0.0)});
  }
  return r;
}
__device__ __forceinline__ D dmaxc(const D &a, double c) { return dkink(a, maxc(a.v, c), a.v.lo >= c, a.v.hi <= c); }
__device__ __forceinline__ D dpos(const D &a) { return dmaxc(a, 0.0); }
__device__ __forceinline__ D dclamp(const D &a, double l, double h) {
  bool inside = a.v.lo >= l && a.v.hi <= h, outside = a.v.hi <= l || a.v.lo >= h;
  return dkink(a, clampi(a.v, l, h), inside, outside);
}
__device__ __forceinline__ D dcos(const D &a) { D r; r.v = icos(a.v); I s = isin(a.v); for (int i = 0; i < NV; ++i) r.g[i] = neg(mul(s, a.g[i])); return r; }
__device__ __forceinline__ D dsin(const D &a) { D r; r.v = isin(a.v); I c = icos(a.v); for (int i = 0; i < NV; ++i) r.g[i] = mul(c, a.g[i]); return r; }

__device__ D g2_over_g1(D l, const D &mu, const D &a2, const D &lam_v) {
  D one = dconst(ip(1.0));
  l = dclamp(dpos(l), 0.0, 1.0);
  D lam_l = dsqrt(dadd(a2, dmul(dsub(one, a2), dsqr(l))));
  D q = ddiv(dmul(l, dadd(mu, lam_v)), dadd(dmul(mu, lam_l), dmul(l, lam_v)));
  return dclamp(q, 0.0, 1.0);
}

__device__ D response(const D &c, const D &mz, const D &mu, const D &al, const D &eta) {
  D one = dconst(ip(1.0));
  D sint2 = dmul(dsqr(eta), dsub(one, dsqr(c)));
  D cost = dsqrt(dpos(dsub(one, sint2)));
  D ec = dmul(eta, c);
  D den_s = dmaxc(dadd(ec, cost), 1e-300);
  D den_p = dmaxc(dadd(c, dmul(eta, cost)), 1e-300);
  D rs = ddiv(dsub(ec, cost), den_s);
  D rp = ddiv(dsub(c, dmul(eta, cost)), den_p);
  D F = dclamp(dscale(dadd(dsqr(rs), dsqr(rp)), 0.5), 0.0, 1.0);
  D a2 = dsqr(al);
  D lam_v = dsqrt(dadd(a2, dmul(dsub(one, a2), dsqr(mu))));
  D lr = dsub(dmul(dscale(c, 2.0), mz), mu);
  D A = g2_over_g1(lr, mu, a2, lam_v);
  D lt = dneg(dsub(dmul(dsub(ec, cost), mz), dmul(eta, mu)));
  D B = g2_over_g1(lt, mu, a2, lam_v);
  return dadd(dmul(F, A), dmul(dsub(one, F), B));
}

__device__ D integrand(const D &u1, const D &u2, const D &mu, const D &al, const D &eta) {
  const I TWO_PI = I{6.283185307179585, 6.283185307179587};
  D one = dconst(ip(1.0));
  D s = dsqrt(dsub(one, dsqr(mu)));
  D vx = dmul(al, s), vz = mu;
  D vl = dsqrt(dadd(dsqr(vx), dsqr(vz)));
  D vhx = dclamp(ddiv(vx, vl), 0.0, 1.0), vhz = dclamp(ddiv(vz, vl), 0.0, 1.0);
  D r = dsqrt(u1);
  D phi = dmul(dconst(TWO_PI), u2);
  D t1 = dmul(r, dcos(phi));
  D t2 = dmul(r, dsin(phi));
  D sw = dscale(dadd(one, vhz), 0.5);
  t2 = dadd(dmul(dsub(one, sw), dsqrt(dsub(one, dsqr(t1)))), dmul(sw, t2));
  D nz = dsqrt(dpos(dsub(dsub(one, dsqr(t1)), dsqr(t2))));
  D nhx = dadd(dmul(dneg(t2), vhz), dmul(nz, vhx));
  D nhy = t1;
  D nhz = dadd(dmul(t2, vhx), dmul(nz, vhz));
  D ex = dmul(al, nhx), ey = dmul(al, nhy), ez = dpos(nhz);
  D el2 = dadd(dadd(dsqr(ex), dsqr(ey)), dsqr(ez));
  el2 = dmaxc(el2, dn(fmin(al.v.lo * al.v.lo, 1.0) * 0.999));
  D el = dsqrt(el2);
  D mx = ddiv(ex, el), mz = ddiv(ez, el);
  D c = dclamp(dadd(dmul(mx, s), dmul(mz, mu)), 0.0, 1.0);
  return response(c, mz, mu, al, eta);
}

struct Cell { double mu0, mu1, al0, al1, e0, e1; };

// Enclosure of the integrand over one u-box [x0,x0+w] x [y0,y0+w] (w a power of two) and the
// parameter sub-cell P: plain interval form intersected with the centred form, in [0,1].
__device__ void enclose_box(double x0, double wx, double y0, double wy, const I P[3],
                            const double pc[3], const double pr[3], double *olo, double *ohi,
                            double *owu = nullptr, double *owp = nullptr) {
  I X[NV] = {I{x0, x0 + wx}, I{y0, y0 + wy}, P[0], P[1], P[2]};
  double xc[NV] = {x0 + 0.5 * wx, y0 + 0.5 * wy, pc[0], pc[1], pc[2]};
  double xr[NV] = {0.5 * wx, 0.5 * wy, pr[0], pr[1], pr[2]};
  D S[NV];
  for (int k = 0; k < NV; ++k) { S[k] = dconst(X[k]); S[k].g[k] = ip(1.0); }
  D big = integrand(S[0], S[1], S[2], S[3], S[4]);
  D cen = integrand(dconst(ip(xc[0])), dconst(ip(xc[1])), dconst(ip(xc[2])), dconst(ip(xc[3])), dconst(ip(xc[4])));
  double lo = cen.v.lo, hi = cen.v.hi, wu = 0.0, wp = 0.0;
  for (int k = 0; k < NV; ++k) {
    I t = mul(big.g[k], I{-xr[k], xr[k]});
    lo = dn(lo + t.lo); hi = up(hi + t.hi);
    // centred-form width split: u-box radii (k < 2) vs parameter-box radii (diagnostic only)
    if (k < 2) wu += t.hi - t.lo; else wp += t.hi - t.lo;
  }
  if (owu) { *owu = nan_(wu) ? INF : wu; *owp = nan_(wp) ? INF : wp; }
  if (nan_(lo)) lo = -INF;
  if (nan_(hi)) hi = INF;
  *olo = fmax(fmax(lo, big.v.lo), 0.0);
  *ohi = fmin(fmin(hi, big.v.hi), 1.0);
}

// One block per (cell, sub-cell). Threads stride over the N x N u-boxes.
__global__ void cert_kernel(const Cell *cells, int Pm, int Pa, int Pe, int N, int K,
                            double refine_tol, int box_begin, int box_end,
                            double *out_lo, double *out_hi) {
  const int sub = blockIdx.x, nsub = Pm * Pa * Pe;
  const int ci = blockIdx.y;
  const Cell C = cells[ci];
  const int im = sub % Pm, ia = (sub / Pm) % Pa, ie = sub / (Pm * Pa);
  // sub-cell parameter intervals (endpoints rounded outward)
  double dm = (C.mu1 - C.mu0) / Pm, da = (C.al1 - C.al0) / Pa, de = (C.e1 - C.e0) / Pe;
  I P[3] = {I{dn(C.mu0 + dm * im), up(C.mu0 + dm * (im + 1))},
            I{dn(C.al0 + da * ia), up(C.al0 + da * (ia + 1))},
            I{dn(C.e0 + de * ie), up(C.e0 + de * (ie + 1))}};
  P[0] = clampi(P[0], C.mu0, C.mu1); P[1] = clampi(P[1], C.al0, C.al1); P[2] = clampi(P[2], C.e0, C.e1);
  double pc[3], pr[3];
  for (int k = 0; k < 3; ++k) { pc[k] = 0.5 * (P[k].lo + P[k].hi); pr[k] = up(fmax(pc[k] - P[k].lo, P[k].hi - pc[k])); }
  const double h = 1.0 / N, area = h * h;  // exact for power-of-two N
  double slo = 0.0, shi = 0.0;
  for (int b = box_begin + threadIdx.x; b < box_end; b += blockDim.x) {
    const int bi = b % N, bj = b / N;
    double blo, bhi;
    enclose_box(bi * h, h, bj * h, h, P, pc, pr, &blo, &bhi);
    if (bhi - blo > refine_tol && K > 1) {
      // local refinement: K x K sub-boxes (two levels for the worst ones)
      const double hk = h / K, ak = hk * hk;
      double rlo = 0.0, rhi = 0.0;
      for (int q = 0; q < K * K; ++q) {
        double x0 = bi * h + (q % K) * hk, y0 = bj * h + (q / K) * hk, l, u;
        enclose_box(x0, hk, y0, hk, P, pc, pr, &l, &u);
        if (u - l > refine_tol) {
          const double hk2 = hk / K, ak2 = hk2 * hk2;
          double l2s = 0.0, u2s = 0.0;
          for (int q2 = 0; q2 < K * K; ++q2) {
            double l2, u2;
            enclose_box(x0 + (q2 % K) * hk2, hk2, y0 + (q2 / K) * hk2, hk2, P, pc, pr, &l2, &u2);
            l2s = dn(l2s + dn(l2 * ak2)); u2s = up(u2s + up(u2 * ak2));
          }
          rlo = dn(rlo + l2s); rhi = up(rhi + u2s);
        } else {
          rlo = dn(rlo + dn(l * ak)); rhi = up(rhi + up(u * ak));
        }
      }
      slo = dn(slo + rlo); shi = up(shi + rhi);
    } else {
      slo = dn(slo + dn(blo * area));
      shi = up(shi + up(bhi * area));
    }
  }
  __shared__ double rl[256], rh[256];
  rl[threadIdx.x] = slo; rh[threadIdx.x] = shi;
  __syncthreads();
  for (int s = blockDim.x / 2; s > 0; s >>= 1) {
    if (threadIdx.x < s) { rl[threadIdx.x] = dn(rl[threadIdx.x] + rl[threadIdx.x + s]); rh[threadIdx.x] = up(rh[threadIdx.x] + rh[threadIdx.x + s]); }
    __syncthreads();
  }
  if (threadIdx.x == 0) { out_lo[ci * nsub + sub] = rl[0]; out_hi[ci * nsub + sub] = rh[0]; }
}

// Adaptive u-grid: enclose an explicit list of (parameter box, u-box) pairs, one thread each.
struct UBox { double x0, y0, w; int pb; int pad; };
__global__ void ubox_kernel(const UBox *ub, int n, const Cell *pboxes, double *out_lo, double *out_hi,
                            double *out_wu, double *out_wp) {
  const int t = blockIdx.x * blockDim.x + threadIdx.x;
  if (t >= n) return;
  const UBox u = ub[t];
  const Cell C = pboxes[u.pb];
  I P[3] = {I{C.mu0, C.mu1}, I{C.al0, C.al1}, I{C.e0, C.e1}};
  double pc[3], pr[3];
  for (int k = 0; k < 3; ++k) { pc[k] = 0.5 * (P[k].lo + P[k].hi); pr[k] = up(fmax(pc[k] - P[k].lo, P[k].hi - pc[k])); }
  enclose_box(u.x0, u.w, u.y0, u.w, P, pc, pr, &out_lo[t], &out_hi[t], &out_wu[t], &out_wp[t]);
}

#define CK(x) do { hipError_t e_ = (x); if (e_ != hipSuccess) { fprintf(stderr, "HIP: %s (%s:%d)\n", hipGetErrorString(e_), __FILE__, __LINE__); exit(1); } } while (0)

#ifdef CERT_WITH_TSD
// Enclose a list of parameter boxes (one block per (box, eta slice)), chunked over the
// u-grid so every launch stays short. Lower/upper per box over its eta slices.
static void enclose_boxes(const std::vector<Cell> &boxes, int Pe, int N, int K, double rtol,
                          int chunk_total, int pause_us, std::vector<double> *lo,
                          std::vector<double> *hi) {
  const int nb = (int)boxes.size();
  lo->assign(nb, 1.0); hi->assign(nb, 0.0);
  const int maxb = 4096;  // boxes per launch group (grid y)
  Cell *dc; double *dlo, *dhi;
  CK(hipMalloc(&dc, sizeof(Cell) * maxb));
  CK(hipMalloc(&dlo, sizeof(double) * maxb * Pe)); CK(hipMalloc(&dhi, sizeof(double) * maxb * Pe));
  std::vector<double> plo(maxb * Pe), phi(maxb * Pe), slo, shi;
  for (int g0 = 0; g0 < nb; g0 += maxb) {
    const int ng = std::min(maxb, nb - g0);
    CK(hipMemcpy(dc, &boxes[g0], sizeof(Cell) * ng, hipMemcpyHostToDevice));
    slo.assign(ng * Pe, 0.0); shi.assign(ng * Pe, 0.0);
    // Same work per launch as the uniform mode (32 sub-cells x chunk boxes).
    int chunk = std::max(256, chunk_total / std::max(1, ng * Pe));
    for (int b0 = 0; b0 < N * N; b0 += chunk) {
      int b1 = std::min(N * N, b0 + chunk);
      hipLaunchKernelGGL(cert_kernel, dim3(Pe, ng), dim3(256), 0, 0, dc, 1, 1, Pe, N, K, rtol, b0, b1, dlo, dhi);
      CK(hipGetLastError());
      CK(hipMemcpy(plo.data(), dlo, sizeof(double) * ng * Pe, hipMemcpyDeviceToHost));
      CK(hipMemcpy(phi.data(), dhi, sizeof(double) * ng * Pe, hipMemcpyDeviceToHost));
      for (int q = 0; q < ng * Pe; ++q) {
        slo[q] = nextafter(slo[q] + plo[q], -INFINITY);
        shi[q] = nextafter(shi[q] + phi[q], INFINITY);
      }
      if (pause_us > 0) usleep(pause_us);
    }
    for (int b = 0; b < ng; ++b)
      for (int q = 0; q < Pe; ++q) {
        (*lo)[g0 + b] = fmin((*lo)[g0 + b], fmax(slo[b * Pe + q], 0.0));
        (*hi)[g0 + b] = fmax((*hi)[g0 + b], fmin(shi[b * Pe + q], 1.0));
      }
  }
  (void)hipFree(dc); (void)hipFree(dlo); (void)hipFree(dhi);
}

static inline double dn_h(double x) { return nextafter(x, -INFINITY); }
static inline double up_h(double x) { return nextafter(x, INFINITY); }

// ---- adaptive u-grid (tsd) -------------------------------------------------------------
struct UOpts { bool on = false; int base = 8, min_level = 1, max_level = 10, budget = 65536, pause_us = 20000;
               double tol = 0.01, saturate = 1.0; };  // saturate: split u if wu > saturate * wp

struct UState {
  const std::vector<Cell> *boxes;
  UOpts o;
  int G;  // base grid per box
  std::vector<double> prev_lo, prev_hi, prev_rect;  // previous frontier (rect: x0,x1,y0,y1)
  std::vector<double> sum_lo, sum_hi;  // per box: finalized area-weighted sums (outward)
  std::vector<double> sum_wu, sum_wp;  // per box: area-weighted centred-form width parts
  std::vector<int> leaves;             // per box: current leaf count
  long long evals = 0;
  bool bad = false;
  UBox *d_ub = nullptr; Cell *d_pb = nullptr; double *d_lo = nullptr, *d_hi = nullptr, *d_wu = nullptr, *d_wp = nullptr; int cap = 0;
};

// Rectangle of face f plus the exact checks shared by both quadtrees: 4 corners, axis
// aligned, constant z.
static bool rect_of(const lightusd::tsd::AdaptiveMesh &m, uint32_t f, double r[4], float *z) {
  if (m.face_vertex_counts[f] != 4) return false;
  r[0] = r[2] = INFINITY; r[1] = r[3] = -INFINITY;
  const float *q0 = &m.points[size_t(m.face_vertex_indices[m.face_offsets[f]]) * 3];
  *z = q0[2];
  for (uint32_t k = 0; k < 4; ++k) {
    const float *q = &m.points[size_t(m.face_vertex_indices[m.face_offsets[f] + k]) * 3];
    r[0] = fmin(r[0], q[0]); r[1] = fmax(r[1], q[0]); r[2] = fmin(r[2], q[1]); r[3] = fmax(r[3], q[1]);
    if (q[2] != *z) return false;
  }
  for (uint32_t k = 0; k < 4; ++k) {
    const float *q = &m.points[size_t(m.face_vertex_indices[m.face_offsets[f] + k]) * 3];
    if (!((q[0] == r[0] || q[0] == r[1]) && (q[1] == r[2] || q[1] == r[3]))) return false;
  }
  return r[0] < r[1] && r[2] < r[3];
}

// Children of each split parent must be exactly its four distinct quadrants.
static bool check_quadrants(const lightusd::tsd::AdaptiveMesh &m, uint32_t first, uint32_t n,
                            const std::vector<double> &rect, const std::vector<double> &prev_rect,
                            size_t nprev) {
  std::vector<unsigned char> quad(nprev, 0);
  for (uint32_t i = 0; i < n; ++i) {
    const uint32_t p = m.face_parent[first + i];
    if (p >= nprev) return false;
    const double *P = &prev_rect[4 * p], *r = &rect[4 * i];
    const double xm = 0.5 * (P[0] + P[1]), ym = 0.5 * (P[2] + P[3]);
    if (!(((r[0] == P[0] && r[1] == xm) || (r[0] == xm && r[1] == P[1])) &&
          ((r[2] == P[2] && r[3] == ym) || (r[2] == ym && r[3] == P[3])))) return false;
    unsigned qb = 1u << ((r[0] != P[0]) + 2 * (r[2] != P[2]));
    if (quad[p] & qb) return false;
    quad[p] |= qb;
  }
  for (size_t p = 0; p < nprev; ++p)
    if (quad[p] != 0 && quad[p] != 15) return false;
  return true;
}

static bool u_mark(void *user, int32_t level, const lightusd::tsd::AdaptiveMesh &m,
                   uint32_t first, uint32_t n, uint8_t *refine) {
  UState &S = *(UState *)user;
  const int G = S.G;
  std::vector<UBox> ub(n);
  std::vector<double> rect(4 * n);
  for (uint32_t i = 0; i < n; ++i) {
    const uint32_t f = first + i;
    float z;
    double *r = &rect[4 * i];
    if (!rect_of(m, f, r, &z)) { S.bad = true; return false; }
    const int b = (int)z;
    const uint32_t bf = m.face_source[f];
    if ((double)b != (double)z || b < 0 || b >= (int)S.boxes->size() || (int)(bf / (G * G)) != b) { S.bad = true; return false; }
    if (level == 0) {  // base face (i, j) of box b is [i/G,(i+1)/G] x [j/G,(j+1)/G]
      const int gi = (bf % (G * G)) % G, gj = (bf % (G * G)) / G;
      if (!(r[0] == (double)gi / G && r[1] == (double)(gi + 1) / G && r[2] == (double)gj / G && r[3] == (double)(gj + 1) / G)) { S.bad = true; return false; }
    }
    if (r[1] - r[0] != r[3] - r[2]) { S.bad = true; return false; }
    ub[i] = UBox{r[0], r[2], r[1] - r[0], b, 0};
  }
  if (level > 0 && !check_quadrants(m, first, n, rect, S.prev_rect, S.prev_lo.size())) { S.bad = true; return false; }
  // GPU enclosures, launches of <= 2^18 u-boxes
  std::vector<double> lo(n), hi(n), wu(n), wp(n);
  const int L = 1 << 18;
  if (S.cap < L) {
    CK(hipMalloc(&S.d_ub, sizeof(UBox) * L)); CK(hipMalloc(&S.d_lo, sizeof(double) * L)); CK(hipMalloc(&S.d_hi, sizeof(double) * L));
    CK(hipMalloc(&S.d_wu, sizeof(double) * L)); CK(hipMalloc(&S.d_wp, sizeof(double) * L));
    S.cap = L;
  }
  for (uint32_t b0 = 0; b0 < n; b0 += L) {
    const int k = (int)std::min<uint32_t>(L, n - b0);
    CK(hipMemcpy(S.d_ub, &ub[b0], sizeof(UBox) * k, hipMemcpyHostToDevice));
    hipLaunchKernelGGL(ubox_kernel, dim3((k + 255) / 256), dim3(256), 0, 0, S.d_ub, k, S.d_pb, S.d_lo, S.d_hi, S.d_wu, S.d_wp);
    CK(hipGetLastError());
    CK(hipMemcpy(&lo[b0], S.d_lo, sizeof(double) * k, hipMemcpyDeviceToHost));
    CK(hipMemcpy(&hi[b0], S.d_hi, sizeof(double) * k, hipMemcpyDeviceToHost));
    CK(hipMemcpy(&wu[b0], S.d_wu, sizeof(double) * k, hipMemcpyDeviceToHost));
    CK(hipMemcpy(&wp[b0], S.d_wp, sizeof(double) * k, hipMemcpyDeviceToHost));
    if (S.o.pause_us > 0) usleep(S.o.pause_us);
  }
  S.evals += n;
  for (uint32_t i = 0; i < n; ++i) {
    if (std::isnan(lo[i])) lo[i] = 0.0;
    if (std::isnan(hi[i])) hi[i] = 1.0;
    lo[i] = fmax(lo[i], 0.0); hi[i] = fmin(hi[i], 1.0);
    if (level > 0) {
      const uint32_t p = m.face_parent[first + i];
      lo[i] = fmax(lo[i], S.prev_lo[p]); hi[i] = fmin(hi[i], S.prev_hi[p]);
    }
  }
  // Mark: local width above tolerance, widest first, within each box's leaf budget.
  // Only u-boxes whose u-radius part dominates (wu > --u-saturate x wp) are split.
  if (level < S.o.max_level) {
    std::vector<std::pair<double, uint32_t>> cand;
    for (uint32_t i = 0; i < n; ++i) {
      const double w = hi[i] - lo[i];
      // Split by dominant part: halving a u-box only shrinks the u-radius term of the
      // centred form; where the parameter-radius term dominates, splitting u is wasted
      // (the parameter quadtree is told via the per-box sums below).
      if (level >= S.o.min_level && !(wu[i] > S.o.saturate * wp[i])) continue;
      // priority: contribution to the box's integral width (width x area)
      if (level < S.o.min_level || w > S.o.tol) cand.push_back({level < S.o.min_level ? INFINITY : w * ub[i].w * ub[i].w, i});
    }
    std::sort(cand.begin(), cand.end(), [](auto &a, auto &b) { return a.first > b.first; });
    for (auto &c : cand) {
      int &lv = S.leaves[ub[c.second].pb];
      if (level >= S.o.min_level && lv + 3 > S.o.budget) continue;
      refine[c.second] = 1; lv += 3;
    }
  }
  for (uint32_t i = 0; i < n; ++i)
    if (!refine[i]) {
      const double area = ub[i].w * ub[i].w;  // exact: dyadic side
      const int b = ub[i].pb;
      S.sum_lo[b] = nextafter(S.sum_lo[b] + nextafter(lo[i] * area, -INFINITY), -INFINITY);
      S.sum_hi[b] = nextafter(S.sum_hi[b] + nextafter(hi[i] * area, INFINITY), INFINITY);
      S.sum_wu[b] += fmin(wu[i], 1.0) * area; S.sum_wp[b] += fmin(wp[i], 1.0) * area;
    }
  S.prev_lo.swap(lo); S.prev_hi.swap(hi); S.prev_rect.swap(rect);
  return true;
}

// Enclose each parameter box (full box, eta included) with an adaptive u-grid.
static bool enclose_boxes_uadaptive(const std::vector<Cell> &boxes, const UOpts &o,
                                    std::vector<double> *lo, std::vector<double> *hi, long long *evals,
                                    std::vector<double> *Wu, std::vector<double> *Wp) {
  const int nb = (int)boxes.size(), G = o.base;
  // boxes per tsd run: bounded by base faces and by the leaf budget (memory)
  const int group = std::max(1, std::min(nb, std::min((1 << 20) / (G * G), (1 << 23) / std::max(1, o.budget))));
  lo->assign(nb, 0.0); hi->assign(nb, 1.0); Wu->assign(nb, 0.0); Wp->assign(nb, 0.0);
  for (int g0 = 0; g0 < nb; g0 += group) {
    const int ng = std::min(group, nb - g0);
    std::vector<Cell> sub(boxes.begin() + g0, boxes.begin() + g0 + ng);
    std::vector<float> pts; std::vector<uint32_t> counts, fvi;
    pts.reserve(size_t(ng) * (G + 1) * (G + 1) * 3);
    for (int b = 0; b < ng; ++b) {
      const uint32_t vb = uint32_t(pts.size() / 3);
      for (int j = 0; j <= G; ++j)
        for (int i = 0; i <= G; ++i) { pts.push_back((float)i / G); pts.push_back((float)j / G); pts.push_back((float)b); }
      for (int j = 0; j < G; ++j)
        for (int i = 0; i < G; ++i) {
          counts.push_back(4);
          uint32_t a = vb + j * (G + 1) + i;
          fvi.push_back(a); fvi.push_back(a + 1); fvi.push_back(a + G + 2); fvi.push_back(a + G + 1);
        }
    }
    lightusd::tsd::MeshView v;
    v.points = pts.data(); v.num_points = uint32_t(pts.size() / 3);
    v.face_vertex_counts = counts.data(); v.num_faces = uint32_t(counts.size());
    v.face_vertex_indices = fvi.data(); v.num_face_vertex_indices = uint32_t(fvi.size());
    UState S;
    S.boxes = &sub; S.o = o; S.G = G;
    S.sum_lo.assign(ng, 0.0); S.sum_hi.assign(ng, 0.0); S.leaves.assign(ng, G * G);
    S.sum_wu.assign(ng, 0.0); S.sum_wp.assign(ng, 0.0);
    CK(hipMalloc(&S.d_pb, sizeof(Cell) * ng));
    CK(hipMemcpy(S.d_pb, sub.data(), sizeof(Cell) * ng, hipMemcpyHostToDevice));
    lightusd::tsd::AdaptiveOptions ao;
    ao.max_level = o.max_level;
    ao.max_faces = uint32_t(std::min<long long>((long long)ng * (o.budget + 8), 0x7fffffffLL));
    lightusd::tsd::AdaptiveMesh m;
    std::string err;
    lightusd::tsd::Result r = lightusd::tsd::RefineAdaptive(v, ao, u_mark, &S, &m, &err);
    (void)hipFree(S.d_pb);
    if (S.cap) { (void)hipFree(S.d_ub); (void)hipFree(S.d_lo); (void)hipFree(S.d_hi); (void)hipFree(S.d_wu); (void)hipFree(S.d_wp); }
    if (r != lightusd::tsd::Result::Success || S.bad) {
      fprintf(stderr, "u-adaptive refinement failed: %s%s\n", err.c_str(), S.bad ? " (partition check)" : "");
      return false;
    }
    // leaves must tile [0,1]^2 per box: total area check (exact dyadic sums)
    std::vector<double> area(ng, 0.0);
    for (size_t f = 0; f < m.face_vertex_counts.size(); ++f) {
      double rr[4]; float z;
      if (!rect_of(m, (uint32_t)f, rr, &z)) return false;
      area[(int)z] += (rr[1] - rr[0]) * (rr[3] - rr[2]);
    }
    for (int b = 0; b < ng; ++b) {
      if (area[b] != 1.0) { fprintf(stderr, "u-adaptive: box %d leaves cover %.17g\n", b, area[b]); return false; }
      (*lo)[g0 + b] = fmax(S.sum_lo[b], 0.0); (*hi)[g0 + b] = fmin(S.sum_hi[b], 1.0);
      (*Wu)[g0 + b] = S.sum_wu[b]; (*Wp)[g0 + b] = S.sum_wp[b];
    }
    *evals += S.evals;
  }
  return true;
}

struct AdaptState {
  Cell cell;
  int Pe, N, K, chunk_total, pause_us, min_level, budget, level_cap;
  double rtol, tol, saturate;
  bool upper_only;
  UOpts u;
  long long uevals = 0;
  // bounds of the previous frontier (children intersect with their parent's)
  std::vector<double> prev_lo, prev_hi, prev_w;  // prev_w: parent width before its split
  std::vector<double> prev_rect;  // 4 doubles per previous frontier face
  std::vector<double> final_lo, final_hi;  // finalized leaves
  double cell_lo = 1.0, cell_hi = 0.0;
  int leaves = 0, evaluated = 0, max_level = 0;
  bool bad_partition = false;
};

static void face_rect(const lightusd::tsd::AdaptiveMesh &m, uint32_t f, double r[4]) {
  r[0] = r[2] = INFINITY; r[1] = r[3] = -INFINITY;
  for (uint32_t k = 0; k < m.face_vertex_counts[f]; ++k) {
    const float *q = &m.points[size_t(m.face_vertex_indices[m.face_offsets[f] + k]) * 3];
    r[0] = fmin(r[0], q[0]); r[1] = fmax(r[1], q[0]);
    r[2] = fmin(r[2], q[1]); r[3] = fmax(r[3], q[1]);
  }
}

static bool adapt_mark(void *user, int32_t level, const lightusd::tsd::AdaptiveMesh &m,
                       uint32_t first, uint32_t n, uint8_t *refine) {
  AdaptState &S = *(AdaptState *)user;
  std::vector<Cell> boxes(n);
  std::vector<double> rect(4 * n);
  for (uint32_t i = 0; i < n; ++i) {
    const uint32_t f = first + i;
    double *r = &rect[4 * i];
    face_rect(m, f, r);
    // exact partition check: 4 corners, axis aligned, a quadrant of the parent
    bool ok = m.face_vertex_counts[f] == 4;
    for (uint32_t k = 0; ok && k < 4; ++k) {
      const float *q = &m.points[size_t(m.face_vertex_indices[m.face_offsets[f] + k]) * 3];
      ok = (q[0] == r[0] || q[0] == r[1]) && (q[1] == r[2] || q[1] == r[3]) && q[2] == 0.0f;
    }
    if (level == 0) {
      ok = ok && r[0] == S.cell.mu0 && r[1] == S.cell.mu1 && r[2] == S.cell.al0 && r[3] == S.cell.al1;
    } else {
      const uint32_t p = m.face_parent[f];
      ok = ok && p < S.prev_lo.size();
      if (ok) {
        const double *P = &S.prev_rect[4 * p];
        const double xm = 0.5 * (P[0] + P[1]), ym = 0.5 * (P[2] + P[3]);
        ok = ((r[0] == P[0] && r[1] == xm) || (r[0] == xm && r[1] == P[1])) &&
             ((r[2] == P[2] && r[3] == ym) || (r[2] == ym && r[3] == P[3]));
      }
    }
    if (!ok) { S.bad_partition = true; return false; }
    boxes[i] = Cell{r[0], r[1], r[2], r[3], S.cell.e0, S.cell.e1};
  }
  // (distinctness of the four children: each parent is split exactly once by tsd and
  //  yields 4 children; checked by counting below)
  if (level > 0) {
    std::vector<int> nchild(S.prev_lo.size(), 0);
    std::vector<unsigned> quad(S.prev_lo.size(), 0);
    for (uint32_t i = 0; i < n; ++i) {
      const uint32_t p = m.face_parent[first + i];
      const double *P = &S.prev_rect[4 * p];
      unsigned qb = 1u << ((rect[4 * i] != P[0]) + 2 * (rect[4 * i + 2] != P[2]));
      if (quad[p] & qb) { S.bad_partition = true; return false; }
      quad[p] |= qb; nchild[p]++;
    }
    for (size_t p = 0; p < nchild.size(); ++p)
      if (nchild[p] != 0 && nchild[p] != 4) { S.bad_partition = true; return false; }
  }
  std::vector<double> lo, hi, Wu, Wp;
  if (S.u.on) {
    // eta split into Pe slices, each its own box; a parameter box takes the union.
    std::vector<Cell> eb;
    for (uint32_t i = 0; i < n; ++i)
      for (int q = 0; q < S.Pe; ++q) {
        Cell c = boxes[i];
        const double de = (c.e1 - c.e0) / S.Pe;
        c.e0 = q ? dn_h(S.cell.e0 + de * q) : S.cell.e0;
        c.e1 = q + 1 < S.Pe ? up_h(S.cell.e0 + de * (q + 1)) : S.cell.e1;
        c.e0 = fmax(c.e0, S.cell.e0); c.e1 = fmin(c.e1, S.cell.e1);
        eb.push_back(c);
      }
    std::vector<double> el, eh, ewu, ewp;
    if (!enclose_boxes_uadaptive(eb, S.u, &el, &eh, &S.uevals, &ewu, &ewp)) { S.bad_partition = true; return false; }
    lo.assign(n, 1.0); hi.assign(n, 0.0); Wu.assign(n, 0.0); Wp.assign(n, 0.0);
    for (uint32_t i = 0; i < n; ++i)
      for (int q = 0; q < S.Pe; ++q) {
        lo[i] = fmin(lo[i], el[i * S.Pe + q]); hi[i] = fmax(hi[i], eh[i * S.Pe + q]);
        Wu[i] = fmax(Wu[i], ewu[i * S.Pe + q]); Wp[i] = fmax(Wp[i], ewp[i * S.Pe + q]);
      }
  } else {
    enclose_boxes(boxes, S.Pe, S.N, S.K, S.rtol, S.chunk_total, S.pause_us, &lo, &hi);
  }
  S.evaluated += n;
  S.max_level = std::max(S.max_level, (int)level);
  for (uint32_t i = 0; i < n; ++i)
    if (level > 0) {
      const uint32_t p = m.face_parent[first + i];
      lo[i] = fmax(lo[i], S.prev_lo[p]); hi[i] = fmin(hi[i], S.prev_hi[p]);
    }
  // Saturation: if splitting the parent did not shrink the width by the factor
  // `saturate`, the u-grid (not the parameter box) dominates: stop splitting here.
  std::vector<double> pw(n, INFINITY);
  std::vector<char> sat(n, 0);
  for (uint32_t i = 0; i < n; ++i)
    if (level > 0) {
      const uint32_t p = m.face_parent[first + i];
      pw[i] = S.prev_hi[p] - S.prev_lo[p];
      // progress of the quantity that matters: the upper bound (upper-only) or the width
      const double gain = S.upper_only ? S.prev_hi[p] - hi[i] : pw[i] - (hi[i] - lo[i]);
      const bool clamped = S.prev_hi[p] >= 1.0 || (!S.upper_only && S.prev_lo[p] <= 0.0);
      sat[i] = level > S.min_level + 1 && !clamped && gain < (1.0 - S.saturate) * pw[i];
      // With the adaptive u-grid the split is decided by the dominant part instead: split
      // the parameter box only while its integrated parameter-radius width dominates (the
      // u-radius part is the u quadtree's job, bounded by its budget).
      if (S.u.on) sat[i] = level >= S.min_level && !(Wp[i] > S.saturate * Wu[i]);
    }
  // proven bounds on the true max (Lstar) and min (Hstar) over the cell
  double Lstar = 0.0, Hstar = 1.0;
  for (double v : S.final_lo) Lstar = fmax(Lstar, v);
  for (double v : S.final_hi) Hstar = fmin(Hstar, v);
  for (uint32_t i = 0; i < n; ++i) { Lstar = fmax(Lstar, lo[i]); Hstar = fmin(Hstar, hi[i]); }
  // candidates, most useful first (largest upper excess), within the leaf budget
  std::vector<std::pair<double, uint32_t>> cand;
  for (uint32_t i = 0; i < n; ++i) {
    if (level >= S.level_cap) break;  // tsd ignores marks at the cap
    bool want = level < S.min_level;
    if (!want && !sat[i] && hi[i] - lo[i] > S.tol) {
      double gain = hi[i] - (Lstar + S.tol);
      if (!S.upper_only) gain = fmax(gain, (Hstar - S.tol) - lo[i]);
      want = gain > 0;
    }
    if (want) cand.push_back({level < S.min_level ? INFINITY : hi[i] - Lstar, i});
  }
  std::sort(cand.begin(), cand.end(), [](auto &a, auto &b) { return a.first > b.first; });
  int leaves_now = (int)S.final_lo.size() + (int)n;
  for (auto &c : cand) {
    if (leaves_now + 3 > S.budget && level >= S.min_level) break;
    refine[c.second] = 1; leaves_now += 3;
  }
  // unrefined frontier faces are final; the refined ones live on in their children
  for (uint32_t i = 0; i < n; ++i)
    if (!refine[i]) { S.final_lo.push_back(lo[i]); S.final_hi.push_back(hi[i]); }
  S.prev_lo = lo; S.prev_hi = hi; S.prev_rect = rect;
  return true;
}

// Returns false on a partition/tsd failure.
static bool certify_cell_adaptive(const Cell &c, AdaptState proto, int max_level, double *olo,
                                  double *ohi, int *leaves, int *evaluated, int *depth) {
  AdaptState S = proto;
  S.cell = c;
  const float pts[12] = {(float)c.mu0, (float)c.al0, 0, (float)c.mu1, (float)c.al0, 0,
                         (float)c.mu1, (float)c.al1, 0, (float)c.mu0, (float)c.al1, 0};
  if ((double)pts[0] != c.mu0 || (double)pts[3] != c.mu1 || (double)pts[1] != c.al0 || (double)pts[7] != c.al1) {
    fprintf(stderr, "cell corners not exact in binary32\n"); return false;
  }
  const uint32_t counts[1] = {4}, fvi[4] = {0, 1, 2, 3};
  lightusd::tsd::MeshView v;
  v.points = pts; v.num_points = 4; v.face_vertex_counts = counts; v.num_faces = 1;
  v.face_vertex_indices = fvi; v.num_face_vertex_indices = 4;
  lightusd::tsd::AdaptiveOptions ao;
  ao.max_level = max_level;
  S.level_cap = max_level;
  ao.max_faces = (uint32_t)S.budget + 8;
  lightusd::tsd::AdaptiveMesh m;
  std::string err;
  lightusd::tsd::Result r = lightusd::tsd::RefineAdaptive(v, ao, adapt_mark, &S, &m, &err);
  if (r != lightusd::tsd::Result::Success || S.bad_partition ||
      m.face_vertex_counts.size() != S.final_lo.size()) {
    fprintf(stderr, "adaptive refinement failed: %s%s\n", err.c_str(), S.bad_partition ? " (partition check)" : "");
    return false;
  }
  double l = 1.0, u = 0.0;
  for (size_t i = 0; i < S.final_lo.size(); ++i) { l = fmin(l, S.final_lo[i]); u = fmax(u, S.final_hi[i]); }
  *olo = l; *ohi = u; *leaves = (int)S.final_lo.size(); *evaluated = S.evaluated; *depth = S.max_level;
  if (S.u.on) fprintf(stderr, "  u-boxes evaluated: %lld\n", S.uevals);
  return true;
}
#endif

int main(int argc, char **argv) {
  int MU = 64, AL = 64, Pm = 8, Pa = 8, Pe = 2, N = 256, K = 4, batch = 1;
  int chunk = 8192, pause_us = 20000;
  const char *part_json = nullptr;
  bool resume = false;
  int ckpt_every = 0;  // 0: 64 cells (uniform), every cell (adaptive)
  double rtol = 0.05;
  double halfw = 0.01, mu_min = 1.0 / 64, al_min = 1.0 / 64;
  std::vector<double> etas = {0.6666666666666666, 1.5, 0.625, 1.6};
  const char *json = nullptr, *header = nullptr;
  int only_cell = -1;  // debug: a single (eta, j, i) flattened index
  double pt_mu = -1, pt_al = 0, pt_eta = 0;  // debug: a degenerate point cell
  bool adaptive = false, upper_only = false;
  double adapt_tol = 0.005, min_width = -1.0, saturate = 0.9;
  int max_level = 8, min_level = 2, leaf_budget = 2048;
  const char *cells_from = nullptr;
#ifdef CERT_WITH_TSD
  UOpts uo;
#endif
  for (int i = 1; i < argc; ++i) {
    if (!strcmp(argv[i], "--mu")) MU = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--alpha")) AL = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--sub")) { Pm = atoi(argv[++i]); Pa = atoi(argv[++i]); Pe = atoi(argv[++i]); }
    else if (!strcmp(argv[i], "--grid")) N = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--batch")) batch = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--chunk")) chunk = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--pause-us")) pause_us = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--checkpoint")) part_json = argv[++i];
    else if (!strcmp(argv[i], "--resume")) resume = true;
    else if (!strcmp(argv[i], "--checkpoint-every")) ckpt_every = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--refine")) { K = atoi(argv[++i]); rtol = atof(argv[++i]); }
    else if (!strcmp(argv[i], "--eta-halfwidth")) halfw = atof(argv[++i]);
    else if (!strcmp(argv[i], "--eta")) { etas.clear(); while (i + 1 < argc && argv[i + 1][0] != '-') etas.push_back(atof(argv[++i])); }
    else if (!strcmp(argv[i], "--json")) json = argv[++i];
    else if (!strcmp(argv[i], "--adaptive")) adaptive = true;
    else if (!strcmp(argv[i], "--upper-only")) upper_only = true;
#ifdef CERT_WITH_TSD
    else if (!strcmp(argv[i], "--u-adaptive")) uo.on = true;
    else if (!strcmp(argv[i], "--u-tol")) uo.tol = atof(argv[++i]);
    else if (!strcmp(argv[i], "--u-base")) uo.base = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--u-min-level")) uo.min_level = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--u-max-level")) uo.max_level = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--u-budget")) uo.budget = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--u-saturate")) uo.saturate = atof(argv[++i]);
#endif
    else if (!strcmp(argv[i], "--adapt-tol")) adapt_tol = atof(argv[++i]);
    else if (!strcmp(argv[i], "--saturate")) saturate = atof(argv[++i]);
    else if (!strcmp(argv[i], "--max-level")) max_level = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--min-level")) min_level = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--leaf-budget")) leaf_budget = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--cells-from")) cells_from = argv[++i];
    else if (!strcmp(argv[i], "--min-width")) min_width = atof(argv[++i]);
    else if (!strcmp(argv[i], "--header")) header = argv[++i];
    else if (!strcmp(argv[i], "--cell")) only_cell = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--point")) { pt_mu = atof(argv[++i]); pt_al = atof(argv[++i]); pt_eta = atof(argv[++i]); }
    else { fprintf(stderr, "unknown arg %s\n", argv[i]); return 2; }
  }
  if (N & (N - 1)) { fprintf(stderr, "--grid must be a power of two (exact box areas)\n"); return 2; }
  std::vector<Cell> cells; std::vector<int> idx;  // idx: flattened (e, j, i)
  for (size_t e = 0; e < etas.size(); ++e)
    for (int j = 0; j < AL; ++j)
      for (int i = 0; i < MU; ++i) {
        int k = (int)(e * AL * MU + j * MU + i);
        if (only_cell >= 0 && k != only_cell) continue;
        double m1 = (i + 1.0) / MU, a1 = (j + 1.0) / AL;
        if (m1 <= mu_min || a1 <= al_min) continue;
        cells.push_back(Cell{fmax(i / (double)MU, mu_min), m1, fmax(j / (double)AL, al_min), a1,
                             etas[e] - halfw, etas[e] + halfw});
        idx.push_back(k);
      }
  if (pt_mu >= 0) { cells.clear(); idx.clear(); cells.push_back(Cell{pt_mu, pt_mu, pt_al, pt_al, pt_eta, pt_eta}); idx.push_back(0); only_cell = 0; }
  const int nsub = Pm * Pa * Pe, nc = (int)cells.size();
#ifndef CERT_WITH_TSD
  if (adaptive) { fprintf(stderr, "--adaptive needs a build with -DCERT_WITH_TSD\n"); return 2; }
#endif
  // Earlier table: re-certify only its cells wider than --min-width, intersect with it.
  std::vector<double> prior_lo(nc, 0.0), prior_hi(nc, 1.0);
  std::vector<char> skip(nc, 0);
  if (cells_from) {
    FILE *pf = fopen(cells_from, "r");
    if (!pf) { fprintf(stderr, "cannot open %s\n", cells_from); return 2; }
    std::vector<double> plo_all(etas.size() * AL * MU, 0.0), phi_all(etas.size() * AL * MU, 1.0);
    std::vector<char> have(etas.size() * AL * MU, 0);
    char line[512];
    while (fgets(line, sizeof line, pf)) {
      int e, j, ii; char a[64], b[64];
      if (sscanf(line, "%*[^{]{\"eta\":%d,\"alpha\":%d,\"mu\":%d,\"lo\":\"%63[^\"]\",\"hi\":\"%63[^\"]\"", &e, &j, &ii, a, b) == 5 ||
          sscanf(line, "{\"eta\":%d,\"alpha\":%d,\"mu\":%d,\"lo\":\"%63[^\"]\",\"hi\":\"%63[^\"]\"", &e, &j, &ii, a, b) == 5) {
        if (e < 0 || e >= (int)etas.size() || j < 0 || j >= AL || ii < 0 || ii >= MU) continue;
        size_t k = (size_t)e * AL * MU + j * MU + ii;
        plo_all[k] = strtod(a, nullptr); phi_all[k] = strtod(b, nullptr); have[k] = 1;
      }
    }
    fclose(pf);
    int todo = 0;
    for (int c = 0; c < nc; ++c) {
      if (!have[idx[c]]) { fprintf(stderr, "%s lacks cell %d (same --mu/--alpha/--eta?)\n", cells_from, idx[c]); return 2; }
      prior_lo[c] = plo_all[idx[c]]; prior_hi[c] = phi_all[idx[c]];
      skip[c] = prior_hi[c] - prior_lo[c] <= min_width;
      todo += !skip[c];
    }
    fprintf(stderr, "%s: re-certifying %d of %d cells (width > %g)\n", cells_from, todo, nc, min_width);
  }
  std::vector<double> lo(nc), hi(nc);
  std::vector<int> leaves_of(nc, 0), depth_of(nc, 0);
  long long total_eval = 0;
  // Checkpoint: "#cfg ..." line naming every setting that changes results, then one
  // "k lo hi [leaves depth]" line per finished cell (hex floats, exact round trip).
  // --resume reloads the finished cells of a checkpoint written with the same settings.
  char cfg[1024];
  {
    int o = snprintf(cfg, sizeof cfg, "#cfg mu %d alpha %d halfw %a sub %d %d %d grid %d refine %d %a adaptive %d",
                     MU, AL, halfw, Pm, Pa, Pe, N, K, rtol, (int)adaptive);
    if (adaptive)
      o += snprintf(cfg + o, sizeof cfg - o, " tol %a sat %a levels %d %d budget %d upper %d", adapt_tol, saturate,
                    min_level, max_level, leaf_budget, (int)upper_only);
#ifdef CERT_WITH_TSD
    if (adaptive && uo.on)
      o += snprintf(cfg + o, sizeof cfg - o, " u %d %d %d %a %a %d", uo.base, uo.min_level, uo.max_level, uo.tol,
                    uo.saturate, uo.budget);
#endif
    // the earlier table by content (FNV-1a 64), not path, so checkpoints move between hosts
    unsigned long long fh = 0;
    if (cells_from) {
      FILE *hf = fopen(cells_from, "rb");
      if (hf) {
        fh = 1469598103934665603ULL;
        for (int ch; (ch = fgetc(hf)) != EOF;) { fh ^= (unsigned char)ch; fh *= 1099511628211ULL; }
        fclose(hf);
      }
    }
    if (cells_from) o += snprintf(cfg + o, sizeof cfg - o, " from fnv1a:%016llx", fh);
    else o += snprintf(cfg + o, sizeof cfg - o, " from -");
    o += snprintf(cfg + o, sizeof cfg - o, " minw %a eta", min_width);
    for (size_t e = 0; e < etas.size() && o < (int)sizeof cfg - 32; ++e) o += snprintf(cfg + o, sizeof cfg - o, " %a", etas[e]);
  }
  if (ckpt_every <= 0) ckpt_every = adaptive ? 1 : 64;
  std::vector<char> done(nc, 0);
  if (resume) {
    if (!part_json) { fprintf(stderr, "--resume needs --checkpoint FILE\n"); return 2; }
    FILE *pf = fopen(part_json, "r");
    if (pf) {
      static char line[2048];
      if (!fgets(line, sizeof line, pf) || strncmp(line, cfg, strlen(cfg)) != 0 || (line[strlen(cfg)] != '\n' && line[strlen(cfg)] != 0)) {
        fprintf(stderr, "%s: settings differ from this run (or old format); refusing to resume\n", part_json);
        return 2;
      }
      std::vector<int> pos(etas.size() * AL * MU, -1);
      for (int c = 0; c < nc; ++c) pos[idx[c]] = c;
      int n = 0;
      while (fgets(line, sizeof line, pf)) {
        int k, lv = 0, dp = 0; char a[64], b[64];
        int got = sscanf(line, "%d %63s %63s %d %d", &k, a, b, &lv, &dp);
        if (got < 3 || k < 0 || k >= (int)pos.size() || pos[k] < 0) continue;
        const int c = pos[k];
        lo[c] = strtod(a, nullptr); hi[c] = strtod(b, nullptr);
        if (got == 5) { leaves_of[c] = lv; depth_of[c] = dp; }
        done[c] = 1; ++n;
      }
      fclose(pf);
      fprintf(stderr, "%s: resumed %d finished cells\n", part_json, n);
    }
  }
  Cell *dcells; double *dlo, *dhi;
  // Keep each launch short (a few seconds): long kernels trip the GPU hang watchdog and
  // reset the device (observed: a ~230 s single launch ended in a bus error / GPU reset).
  CK(hipMalloc(&dcells, sizeof(Cell) * batch));
  CK(hipMalloc(&dlo, sizeof(double) * batch * nsub)); CK(hipMalloc(&dhi, sizeof(double) * batch * nsub));
  std::vector<double> blo(batch * nsub), bhi(batch * nsub);
  hipEvent_t t0, t1; hipEventCreate(&t0); hipEventCreate(&t1); hipEventRecord(t0);
  // One cell per launch, and only `chunk` u-boxes per launch: each launch stays well
  // under ~0.1 s so the desktop compositor sharing the GPU is never starved (long
  // compute launches caused GPU resets). Partial sums are combined on the host with
  // outward rounding (lower sums down, upper sums up), so the bound stays rigorous.
  // --batch B: B cells per launch (grid nsub x B) for occupancy; each launch covers chunk/B
  // u-boxes so its duration stays about that of a single-cell launch.
  if (batch < 1) batch = 1;
  std::vector<double> plo(nsub * batch), phi(nsub * batch), slo(nsub * batch), shi(nsub * batch);
  std::vector<char> pre(nc, 0);
  std::vector<double> pre_lo(nc), pre_hi(nc);
  for (int c = 0; c < nc; ++c) {
   if (done[c]) {
    continue;  // from the checkpoint
   } else if (skip[c]) {
    lo[c] = prior_lo[c]; hi[c] = prior_hi[c];
   } else if (adaptive) {
#ifdef CERT_WITH_TSD
    AdaptState proto{};
    proto.Pe = Pe; proto.N = N; proto.K = K; proto.chunk_total = chunk * 32; proto.pause_us = pause_us;
    proto.min_level = min_level; proto.budget = leaf_budget; proto.rtol = rtol; proto.tol = adapt_tol; proto.saturate = saturate;
    proto.upper_only = upper_only;
    uo.pause_us = pause_us; proto.u = uo;
    int ev = 0;
    if (!certify_cell_adaptive(cells[c], proto, max_level, &lo[c], &hi[c], &leaves_of[c], &ev, &depth_of[c])) return 1;
    total_eval += ev;
    lo[c] = fmax(lo[c], prior_lo[c]); hi[c] = fmin(hi[c], prior_hi[c]);
#endif
   } else {
    if (!pre[c]) {  // enclose the next group of up to `batch` pending cells together
      std::vector<int> grp;
      for (int k = c; k < nc && (int)grp.size() < batch; ++k)
        if (!done[k] && !skip[k]) grp.push_back(k);
      const int ng = (int)grp.size();
      std::vector<Cell> gc(ng);
      for (int g = 0; g < ng; ++g) gc[g] = cells[grp[g]];
      CK(hipMemcpy(dcells, gc.data(), sizeof(Cell) * ng, hipMemcpyHostToDevice));
      std::fill(slo.begin(), slo.end(), 0.0); std::fill(shi.begin(), shi.end(), 0.0);
      const int gchunk = std::max(256, chunk / ng);
      for (int b0 = 0; b0 < N * N; b0 += gchunk) {
        int b1 = std::min(N * N, b0 + gchunk);
        hipLaunchKernelGGL(cert_kernel, dim3(nsub, ng), dim3(256), 0, 0, dcells, Pm, Pa, Pe, N, K, rtol, b0, b1, dlo, dhi);
        CK(hipGetLastError());
        CK(hipMemcpy(plo.data(), dlo, sizeof(double) * nsub * ng, hipMemcpyDeviceToHost));
        CK(hipMemcpy(phi.data(), dhi, sizeof(double) * nsub * ng, hipMemcpyDeviceToHost));
        for (int q = 0; q < nsub * ng; ++q) {
          slo[q] = nextafter(slo[q] + plo[q], -INFINITY);
          shi[q] = nextafter(shi[q] + phi[q], INFINITY);
        }
        if (pause_us > 0) usleep(pause_us);
      }
      for (int g = 0; g < ng; ++g) {
        double l = 1.0, u = 0.0;
        for (int q = 0; q < nsub; ++q) { l = fmin(l, fmax(slo[g * nsub + q], 0.0)); u = fmax(u, fmin(shi[g * nsub + q], 1.0)); }
        pre_lo[grp[g]] = l; pre_hi[grp[g]] = u; pre[grp[g]] = 1;
      }
    }
    lo[c] = fmax(pre_lo[c], prior_lo[c]); hi[c] = fmin(pre_hi[c], prior_hi[c]);
   }
    if (c % 64 == 0 || c + 1 == nc) { fprintf(stderr, "%d/%d cells\n", c + 1, nc); fflush(stderr); }
    done[c] = 1;
    if (part_json && ((c + 1) % ckpt_every == 0 || c + 1 == nc)) {  // checkpoint, atomic
      std::string tmp = std::string(part_json) + ".tmp";
      FILE *f = fopen(tmp.c_str(), "w");
      if (f) {
        fprintf(f, "%s\n", cfg);
        for (int k = 0; k < nc; ++k)
          if (done[k]) {
            fprintf(f, "%d %a %a", idx[k], lo[k], hi[k]);
            if (adaptive) fprintf(f, " %d %d", leaves_of[k], depth_of[k]);
            fprintf(f, "\n");
          }
        if (fclose(f) == 0) rename(tmp.c_str(), part_json);
      }
    }
  }
  hipEventRecord(t1); hipEventSynchronize(t1); float ms; hipEventElapsedTime(&ms, t0, t1);
  fprintf(stderr, "done: %d cells, %d sub-cells x %dx%d boxes each, %.1f s\n", nc, nsub, N, N, ms / 1000);
  if (adaptive) fprintf(stderr, "adaptive: %lld sub-cells evaluated\n", total_eval);
  if (only_cell >= 0 && nc == 1) printf("cell %d: [%.6f, %.6f]%s\n", only_cell, lo[0], hi[0], adaptive ? "" : "");
  if (only_cell >= 0 && nc == 1 && adaptive) printf("  leaves %d, depth %d\n", leaves_of[0], depth_of[0]);
  if (json) {
    FILE *f = fopen(json, "w");
    char method[512];
    int mo;
    if (adaptive)
      mo = snprintf(method, sizeof method, "gpu interval+centred form, tsd adaptive quadtree (tol %g, saturate %g, levels %d..%d, budget %d%s) x %d eta, grid %d",
                    adapt_tol, saturate, min_level, max_level, leaf_budget, upper_only ? ", upper only" : "", Pe, N);
    else
      mo = snprintf(method, sizeof method, "gpu interval+centred form, sub-cells %dx%dx%d, grid %d", Pm, Pa, Pe, N);
#ifdef CERT_WITH_TSD
    if (adaptive && uo.on)
      mo += snprintf(method + mo, sizeof method - mo, "; u-grid tsd adaptive (base %d, levels %d..%d, local tol %g, saturate %g, budget %d)",
                     uo.base, uo.min_level, uo.max_level, uo.tol, uo.saturate, uo.budget);
#endif
    if (cells_from) snprintf(method + mo, sizeof method - mo, ", intersected with earlier table");
    fprintf(f, "{\"kind\":\"dielectric-interface-albedo\",\"method\":\"%s\",\n", method);
    fprintf(f, "\"mu_cells\":%d,\"alpha_cells\":%d,\"eta_halfwidth\":%.17g,\"eta\":[", MU, AL, halfw);
    for (size_t e = 0; e < etas.size(); ++e) fprintf(f, "%s%.17g", e ? "," : "", etas[e]);
    fprintf(f, "],\"cells\":[\n");
    for (int c = 0; c < nc; ++c) {
      int k = idx[c], e = k / (AL * MU), j = (k / MU) % AL, i = k % MU;
      fprintf(f, "%s{\"eta\":%d,\"alpha\":%d,\"mu\":%d,\"lo\":\"%a\",\"hi\":\"%a\"", c ? ",\n" : "", e, j, i, lo[c], hi[c]);
      if (adaptive && !skip[c]) fprintf(f, ",\"leaves\":%d,\"depth\":%d", leaves_of[c], depth_of[c]);
      fprintf(f, "}");
    }
    fprintf(f, "\n]}\n"); fclose(f);
  }
  if (header) {
    std::vector<float> tab(etas.size() * AL * MU, 1.0f);
    for (int c = 0; c < nc; ++c) {
      float v = (float)hi[c];
      if ((double)v < hi[c]) v = nextafterf(v, INFINITY);  // round up to binary32
      tab[idx[c]] = fminf(v, 1.0f);
    }
    FILE *f = fopen(header, "w");
    fprintf(f, "/* Generated by materialx-conformance/tools/gpu/certify_albedo_gpu.hip; do not edit.\n"
               " * Certified upper bounds (rounded up to binary32) of the single-scatter\n"
               " * rough-dielectric interface albedo R+T over closed cells\n"
               " * mu in [i/MU, (i+1)/MU], alpha in [j/AL, (j+1)/AL], eta in [c-h, c+h].\n"
               " * Sub-cells %dx%dx%d, %dx%d boxes. 1.0f marks an uncertified (fallback) cell. */\n", Pm, Pa, Pe, N, N);
    fprintf(f, "#pragma once\n#define CERT_ALBEDO_MU %d\n#define CERT_ALBEDO_ALPHA %d\n#define CERT_ALBEDO_ETA_COUNT %zu\n", MU, AL, etas.size());
    fprintf(f, "#define CERT_ALBEDO_ETA_HALFWIDTH %.17g\n", halfw);
    fprintf(f, "static const double cert_albedo_eta[CERT_ALBEDO_ETA_COUNT] = {");
    for (size_t e = 0; e < etas.size(); ++e) fprintf(f, "%s%.17g", e ? ", " : "", etas[e]);
    fprintf(f, "};\nstatic const float cert_albedo_upper_tab[CERT_ALBEDO_ETA_COUNT][CERT_ALBEDO_ALPHA][CERT_ALBEDO_MU] = {\n");
    for (size_t e = 0; e < etas.size(); ++e) {
      fprintf(f, " {\n");
      for (int j = 0; j < AL; ++j) {
        fprintf(f, "  {");
        for (int i = 0; i < MU; ++i) fprintf(f, "%s%.9ef", i ? ", " : "", tab[e * AL * MU + j * MU + i]);
        fprintf(f, "},\n");
      }
      fprintf(f, " },\n");
    }
    fprintf(f, "};\n"); fclose(f);
  }
  return 0;
}
