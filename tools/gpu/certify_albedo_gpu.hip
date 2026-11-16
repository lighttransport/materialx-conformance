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
// Build: hipcc -O3 -ffp-contract=off -fno-fast-math --offload-arch=gfx1201 -o certify_albedo_gpu certify_albedo_gpu.hip
#include <hip/hip_runtime.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <unistd.h>
#include <algorithm>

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
                            const double pc[3], const double pr[3], double *olo, double *ohi) {
  I X[NV] = {I{x0, x0 + wx}, I{y0, y0 + wy}, P[0], P[1], P[2]};
  double xc[NV] = {x0 + 0.5 * wx, y0 + 0.5 * wy, pc[0], pc[1], pc[2]};
  double xr[NV] = {0.5 * wx, 0.5 * wy, pr[0], pr[1], pr[2]};
  D S[NV];
  for (int k = 0; k < NV; ++k) { S[k] = dconst(X[k]); S[k].g[k] = ip(1.0); }
  D big = integrand(S[0], S[1], S[2], S[3], S[4]);
  D cen = integrand(dconst(ip(xc[0])), dconst(ip(xc[1])), dconst(ip(xc[2])), dconst(ip(xc[3])), dconst(ip(xc[4])));
  double lo = cen.v.lo, hi = cen.v.hi;
  for (int k = 0; k < NV; ++k) {
    I t = mul(big.g[k], I{-xr[k], xr[k]});
    lo = dn(lo + t.lo); hi = up(hi + t.hi);
  }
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

#define CK(x) do { hipError_t e_ = (x); if (e_ != hipSuccess) { fprintf(stderr, "HIP: %s (%s:%d)\n", hipGetErrorString(e_), __FILE__, __LINE__); exit(1); } } while (0)

int main(int argc, char **argv) {
  int MU = 64, AL = 64, Pm = 8, Pa = 8, Pe = 2, N = 256, K = 4, batch = 4;
  int chunk = 8192, pause_us = 20000;
  const char *part_json = nullptr;
  double rtol = 0.05;
  double halfw = 0.01, mu_min = 1.0 / 64, al_min = 1.0 / 64;
  std::vector<double> etas = {0.6666666666666666, 1.5, 0.625, 1.6};
  const char *json = nullptr, *header = nullptr;
  int only_cell = -1;  // debug: a single (eta, j, i) flattened index
  double pt_mu = -1, pt_al = 0, pt_eta = 0;  // debug: a degenerate point cell
  for (int i = 1; i < argc; ++i) {
    if (!strcmp(argv[i], "--mu")) MU = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--alpha")) AL = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--sub")) { Pm = atoi(argv[++i]); Pa = atoi(argv[++i]); Pe = atoi(argv[++i]); }
    else if (!strcmp(argv[i], "--grid")) N = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--batch")) batch = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--chunk")) chunk = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--pause-us")) pause_us = atoi(argv[++i]);
    else if (!strcmp(argv[i], "--checkpoint")) part_json = argv[++i];
    else if (!strcmp(argv[i], "--refine")) { K = atoi(argv[++i]); rtol = atof(argv[++i]); }
    else if (!strcmp(argv[i], "--eta-halfwidth")) halfw = atof(argv[++i]);
    else if (!strcmp(argv[i], "--eta")) { etas.clear(); while (i + 1 < argc && argv[i + 1][0] != '-') etas.push_back(atof(argv[++i])); }
    else if (!strcmp(argv[i], "--json")) json = argv[++i];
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
  std::vector<double> lo(nc), hi(nc);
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
  (void)batch;
  std::vector<double> plo(nsub), phi(nsub), slo(nsub), shi(nsub);
  for (int c = 0; c < nc; ++c) {
    CK(hipMemcpy(dcells, &cells[c], sizeof(Cell), hipMemcpyHostToDevice));
    std::fill(slo.begin(), slo.end(), 0.0); std::fill(shi.begin(), shi.end(), 0.0);
    for (int b0 = 0; b0 < N * N; b0 += chunk) {
      int b1 = std::min(N * N, b0 + chunk);
      hipLaunchKernelGGL(cert_kernel, dim3(nsub, 1), dim3(256), 0, 0, dcells, Pm, Pa, Pe, N, K, rtol, b0, b1, dlo, dhi);
      CK(hipGetLastError());
      CK(hipMemcpy(plo.data(), dlo, sizeof(double) * nsub, hipMemcpyDeviceToHost));
      CK(hipMemcpy(phi.data(), dhi, sizeof(double) * nsub, hipMemcpyDeviceToHost));
      for (int q = 0; q < nsub; ++q) {
        slo[q] = nextafter(slo[q] + plo[q], -INFINITY);
        shi[q] = nextafter(shi[q] + phi[q], INFINITY);
      }
      if (pause_us > 0) usleep(pause_us);
    }
    double l = 1.0, u = 0.0;
    for (int q = 0; q < nsub; ++q) { l = fmin(l, fmax(slo[q], 0.0)); u = fmax(u, fmin(shi[q], 1.0)); }
    lo[c] = l; hi[c] = u;
    if (c % 64 == 0 || c + 1 == nc) { fprintf(stderr, "%d/%d cells\n", c + 1, nc); fflush(stderr); }
    if (part_json && (c % 64 == 63)) {  // checkpoint
      FILE *f = fopen(part_json, "w");
      for (int k = 0; k <= c; ++k) fprintf(f, "%d %a %a\n", idx[k], lo[k], hi[k]);
      fclose(f);
    }
  }
  hipEventRecord(t1); hipEventSynchronize(t1); float ms; hipEventElapsedTime(&ms, t0, t1);
  fprintf(stderr, "done: %d cells, %d sub-cells x %dx%d boxes each, %.1f s\n", nc, nsub, N, N, ms / 1000);
  if (only_cell >= 0 && nc == 1) printf("cell %d: [%.6f, %.6f]\n", only_cell, lo[0], hi[0]);
  if (json) {
    FILE *f = fopen(json, "w");
    fprintf(f, "{\"kind\":\"dielectric-interface-albedo\",\"method\":\"gpu interval+centred form, sub-cells %dx%dx%d, grid %d\",\n", Pm, Pa, Pe, N);
    fprintf(f, "\"mu_cells\":%d,\"alpha_cells\":%d,\"eta_halfwidth\":%.17g,\"eta\":[", MU, AL, halfw);
    for (size_t e = 0; e < etas.size(); ++e) fprintf(f, "%s%.17g", e ? "," : "", etas[e]);
    fprintf(f, "],\"cells\":[\n");
    for (int c = 0; c < nc; ++c) {
      int k = idx[c], e = k / (AL * MU), j = (k / MU) % AL, i = k % MU;
      fprintf(f, "%s{\"eta\":%d,\"alpha\":%d,\"mu\":%d,\"lo\":\"%a\",\"hi\":\"%a\"}", c ? ",\n" : "", e, j, i, lo[c], hi[c]);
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
