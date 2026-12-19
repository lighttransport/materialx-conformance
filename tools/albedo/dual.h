/* Untrusted first-order (centred / mean-value) enclosures of the albedo leaf value.
 * A Dv carries an interval value and interval partial derivatives with respect to the five
 * inputs (0: x or u, 1: y or v, 2: μ, 3: α, 4: η). Over a box B with centre c and radii r,
 *   f(B) ⊆ f(c) + Σ_i ∂_i f(B) · [-r_i, r_i].
 * Non-differentiable points: max(0, ·) uses the Clarke hull (Lipschitz), sqrt at 0 and a select
 * whose condition straddles 0 give unbounded derivatives, so the plain interval is used there. */
#ifndef ALBEDO_DUAL_H
#define ALBEDO_DUAL_H
#include "ival.h"

#define ND 5
typedef struct { Iv v; Iv g[ND]; } Dv;

static const Iv IZERO = {0, 0};

static inline Dv dconst(Iv v) { Dv r; r.v = v; for (int k = 0; k < ND; k++) r.g[k] = IZERO; return r; }
static inline Dv dvar(Iv v, int k) { Dv r = dconst(v); r.g[k].lo = r.g[k].hi = 1; return r; }
static inline Iv iscale(Iv a, Iv s) { return imul(a, s); }
static inline Dv dwhole(void) { Dv r; r.v = WHOLE; for (int k = 0; k < ND; k++) r.g[k] = WHOLE; return r; }

static inline Dv dneg(Dv a) { Dv r; r.v = ineg(a.v); for (int k = 0; k < ND; k++) r.g[k] = ineg(a.g[k]); return r; }
static inline Dv dadd(Dv a, Dv b) { Dv r; r.v = iadd(a.v, b.v); for (int k = 0; k < ND; k++) r.g[k] = iadd(a.g[k], b.g[k]); return r; }
static inline Dv dsub(Dv a, Dv b) { Dv r; r.v = isub(a.v, b.v); for (int k = 0; k < ND; k++) r.g[k] = isub(a.g[k], b.g[k]); return r; }
static inline Dv dmul(Dv a, Dv b) {
  Dv r; r.v = imul(a.v, b.v);
  for (int k = 0; k < ND; k++) r.g[k] = iadd(imul(a.g[k], b.v), imul(a.v, b.g[k]));
  return r;
}
static inline Dv dsq(Dv a) {
  Dv r; r.v = isq(a.v); Iv two = {2, 2}; Iv t = imul(two, a.v);
  for (int k = 0; k < ND; k++) r.g[k] = imul(t, a.g[k]);
  return r;
}
static inline Dv dinv(Dv a) {
  Dv r; r.v = iinv(a.v);
  if (a.v.lo <= 0 && a.v.hi >= 0) { for (int k = 0; k < ND; k++) r.g[k] = WHOLE; return r; }
  Iv m = ineg(isq(r.v));
  for (int k = 0; k < ND; k++) r.g[k] = imul(m, a.g[k]);
  return r;
}
static inline Dv ddiv(Dv a, Dv b) {
  Dv r; r.v = idiv(a.v, b.v);
  if (b.v.lo <= 0 && b.v.hi >= 0) { for (int k = 0; k < ND; k++) r.g[k] = WHOLE; return r; }
  Iv ib = iinv(b.v);
  for (int k = 0; k < ND; k++) r.g[k] = imul(isub(a.g[k], imul(r.v, b.g[k])), ib);
  return r;
}
static inline Dv dsqrt(Dv a) {
  Dv r; r.v = isqrt(a.v);
  if (!(r.v.lo > 0)) { for (int k = 0; k < ND; k++) r.g[k] = WHOLE; return r; }
  Iv h = iinv(imul((Iv){2, 2}, r.v));
  for (int k = 0; k < ND; k++) r.g[k] = imul(h, a.g[k]);
  return r;
}
static inline Iv ihull0(Iv g) { if (isnai(g)) return WHOLE; Iv r = {fmin(0, g.lo), fmax(0, g.hi)}; return r; }
static inline Dv dnonneg(Dv a) {
  Dv r; r.v = inonneg(a.v);
  if (isnai(a.v)) { for (int k = 0; k < ND; k++) r.g[k] = WHOLE; return r; }
  if (a.v.lo >= 0) return a;
  if (a.v.hi <= 0) return dconst(r.v);
  for (int k = 0; k < ND; k++) r.g[k] = ihull0(a.g[k]);
  return r;
}
/* clamp to [lo, hi]: Lipschitz, Clarke hull with 0 when the value meets a bound */
static inline Dv dclamp(Dv a, double lo, double hi) {
  Dv r; Iv b = {lo, hi}; r.v = imeet(b, a.v);
  if (isnai(a.v)) { r.v = b; for (int k = 0; k < ND; k++) r.g[k] = WHOLE; return r; }
  if (a.v.lo >= lo && a.v.hi <= hi) return a;
  if (a.v.hi <= lo || a.v.lo >= hi) return dconst(r.v);
  for (int k = 0; k < ND; k++) r.g[k] = ihull0(a.g[k]);
  return r;
}
static inline Dv dsel(Dv c, Dv a, Dv b) {
  if (isnai(c.v)) { Dv r = dwhole(); r.v = ihull(a.v, b.v); return r; }
  if (c.v.hi <= 0) return a;
  if (c.v.lo > 0) return b;
  Dv r = dwhole(); r.v = isel(c.v, a.v, b.v); return r;
}

static inline Dv run_prog_d(const AOp *p, int n, const Dv *env, Dv *r) {
  for (int k = 0; k < n; k++) {
    const AOp o = p[k];
    switch (o.k) {
      case 0: r[k] = env[o.a < 6 ? o.a : 2]; break;
      case 1: r[k] = dconst(iv((double)o.a / (double)o.b, (double)o.a / (double)o.b)); break;
      case 2: r[k] = dneg(r[o.a]); break;
      case 3: r[k] = dadd(r[o.a], r[o.b]); break;
      case 4: r[k] = dsub(r[o.a], r[o.b]); break;
      case 5: r[k] = dmul(r[o.a], r[o.b]); break;
      case 6: r[k] = dsq(r[o.a]); break;
      case 7: r[k] = dinv(r[o.a]); break;
      case 8: r[k] = ddiv(r[o.a], r[o.b]); break;
      case 9: r[k] = dsqrt(r[o.a]); break;
      case 10: r[k] = dnonneg(r[o.a]); break;
      default: r[k] = dsel(r[o.a], r[o.b], r[o.c]); break;
    }
  }
  return r[n - 1];
}

/* cos and sin of s·t where t is the input k with value interval [t0, t1] */
static inline void dcossin(double s, double t0, double t1, int k, Dv *c, Dv *sn) {
  double x0 = dn(s * t0), x1 = up(s * t1);
  Iv ci = icos(x0, x1), si = isin(x0, x1);
  Iv S = iv(s, s);
  *c = dconst(ci); *sn = dconst(si);
  c->g[k] = ineg(imul(S, si));
  sn->g[k] = imul(S, ci);
}

/* T + F (R - T) with F met with [floor, 1] and R, T met with [0, 1]; h are half-vector duals. */
static inline Dv response_d(int iso, Dv mu, Dv al, Dv eta, double floor_lo, const Dv *h) {
  Dv r[128], st[6];
  st[0] = mu; st[1] = al; st[2] = eta; st[3] = h[0]; st[4] = h[1]; st[5] = h[2];
  Dv F = dclamp(run_prog_d(fresnelProg, fresnelLen, st, r), floor_lo, 1);
  (void)fresnelRoot;
  Dv R, T;
  if (iso) {
    run_prog_d(isoRProg, isoRLen, st, r); R = dclamp(r[isoRRoot], 0, 1);
    run_prog_d(isoTProg, isoTLen, st, r); T = dclamp(r[isoTRoot], 0, 1);
  } else {
    run_prog_d(anisoRProg, anisoRLen, st, r); R = dclamp(r[anisoRRoot], 0, 1);
    run_prog_d(anisoTProg, anisoTLen, st, r); T = dclamp(r[anisoTRoot], 0, 1);
  }
  return dadd(T, dmul(F, dsub(R, T)));
}

/* Integrand as a dual over the box: map 0 = VNDF (u,v), 1 = half (x,y). */
static inline Dv integrand_d(int half, Iv mu, Iv al, Iv eta, double fl, double a, double b, double c, double d) {
  Dv M = dvar(mu, 2), A = dvar(al, 3), H = dvar(eta, 4);
  if (!half) {
    Dv env[6], rr[128], hh[3];
    env[0] = M; env[1] = A; env[2] = H; env[3] = dvar(iv(c, d), 1);
    dcossin(2 * M_PI, a, b, 0, &env[4], &env[5]);
    if (b >= 1) { env[4].v.lo = -1; env[4].v.hi = 1; }
    run_prog_d(halfProg, halfLen, env, rr);
    hh[0] = rr[half0Root]; hh[1] = rr[half1Root]; hh[2] = rr[half2Root];
    return response_d(mu.hi <= 1 && d < 1, M, A, H, fl, hh);
  }
  Dv sw, cw, cp, sp;
  dcossin(M_PI / 2, a, b, 0, &cw, &sw);
  dcossin(2 * M_PI, c, d, 1, &cp, &sp);
  if (d >= 1) { cp.v.lo = -1; cp.v.hi = 1; }
  sw = dclamp(sw, 0, 1); cw = dclamp(cw, 0, 1);
  Dv rho = dsqrt(dadd(dsq(cw), dmul(dsq(A), dsq(sw))));
  Dv asw = dmul(A, sw), hh[3];
  hh[0] = dclamp(ddiv(dmul(asw, cp), rho), -1, 1);
  hh[1] = dclamp(ddiv(dmul(asw, sp), rho), -1, 1);
  hh[2] = dclamp(ddiv(cw, rho), 0, 1);
  Dv one = dconst((Iv){1, 1}), two = dconst((Iv){2, 2});
  Dv s = dsqrt(dsub(one, dsq(M)));
  Dv q = dnonneg(dadd(dmul(dmul(dmul(two, s), A), dmul(dsq(sw), cp)), dmul(dmul(two, M), dmul(sw, cw))));
  Dv a2 = dsq(A);
  Dv lam = dsqrt(dadd(a2, dmul(dsub(one, a2), dsq(M))));
  Dv W = dmul(ddiv(dconst(iv(M_PI, M_PI)), dadd(M, lam)), q);
  if (!isnai(W.v) && W.v.hi <= 0) return dconst(IZERO);
  Dv V = response_d(1, M, A, H, fl, hh);
  if (isnai(V.v)) { /* response in [0,1] on facing normals: W · [0,1], no derivative */
    Dv r = dwhole(); r.v = imul(W.v, (Iv){0, 1}); return r;
  }
  return dmul(W, V);
}

/* Upper bound of the integrand over the box: min of the plain and centred forms. */
static inline double leaf_upper_c(int half, Iv mu, Iv al, Iv eta, double fl,
                                  double a, double b, double c, double d) {
  Dv big = integrand_d(half, mu, al, eta, fl, a, b, c, d);
  double plain = isnai(big.v) ? INFINITY : big.v.hi;
  if (!half && plain > 1) plain = 1;
  double cx[ND] = {(a + b) / 2, (c + d) / 2, (mu.lo + mu.hi) / 2, (al.lo + al.hi) / 2, (eta.lo + eta.hi) / 2};
  double rx[ND] = {up((b - a) / 2), up((d - c) / 2), up((mu.hi - mu.lo) / 2), up((al.hi - al.lo) / 2),
                   up((eta.hi - eta.lo) / 2)};
  Dv f0 = integrand_d(half, ipt(cx[2]), ipt(cx[3]), ipt(cx[4]), fl, cx[0], cx[0], cx[1], cx[1]);
  if (isnai(f0.v)) return plain;
  double hi = f0.v.hi;
  for (int k = 0; k < ND; k++) {
    Iv g = big.g[k];
    if (isnai(g)) return plain;
    hi = up(hi + up(fmax(fabs(g.lo), fabs(g.hi)) * rx[k]));
  }
  if (!isfinite(hi)) return plain;
  return hi < plain ? hi : plain;
}
#endif
