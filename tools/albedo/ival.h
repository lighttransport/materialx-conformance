/* Outward-padded binary64 interval evaluation of the Rocq albedo leaf programs.
 *
 * Untrusted: this only proposes leaf bounds and subdivisions. The Rocq checker
 * (verif/rocq/MtlxAlbedo/Leaf.v, leafValue) re-evaluates every leaf with CoqInterval.
 * Each operation rounds to nearest and then widens by one ulp in each direction, which is
 * at least as wide as directed rounding. Where CoqInterval's behaviour is not mirrored
 * exactly (sqrt of a negative lower end, division by an interval containing 0) the result
 * is the whole line, which is never narrower.
 */
#pragma once
#include <math.h>
#include "albedo_progs.h"

typedef struct { double lo, hi; } Iv;

/* WHOLE is CoqInterval's Inan ("no information", possibly undefined): it propagates through
 * arithmetic, unlike an interval with infinite bounds. */
static const Iv WHOLE = {NAN, NAN};

static inline double dn(double x) { return nextafter(x, -INFINITY); }
static inline double up(double x) { return nextafter(x, INFINITY); }
static inline int isnai(Iv a) { return isnan(a.lo) || isnan(a.hi); }
static inline int bad(Iv a) { return isnai(a) || a.lo > a.hi; }
static inline Iv iv(double lo, double hi) {
  Iv r = {dn(lo), up(hi)};
  if (bad(r)) return WHOLE;
  return r;
}
static inline Iv ipt(double x) { Iv r = {x, x}; return r; }

static inline Iv iadd(Iv a, Iv b) { if (isnai(a) || isnai(b)) return WHOLE; return iv(a.lo + b.lo, a.hi + b.hi); }
static inline Iv isub(Iv a, Iv b) { if (isnai(a) || isnai(b)) return WHOLE; return iv(a.lo - b.hi, a.hi - b.lo); }
static inline Iv ineg(Iv a) { if (isnai(a)) return WHOLE; Iv r = {-a.hi, -a.lo}; return r; }
static inline double mul0(double x, double y) { return (x == 0 || y == 0) ? 0 : x * y; }
static inline Iv imul(Iv a, Iv b) {
  if (isnai(a) || isnai(b)) return WHOLE;
  double p[4] = {mul0(a.lo, b.lo), mul0(a.lo, b.hi), mul0(a.hi, b.lo), mul0(a.hi, b.hi)};
  double lo = p[0], hi = p[0];
  for (int k = 1; k < 4; k++) {
    if (isnan(p[k])) return WHOLE;
    if (p[k] < lo) lo = p[k];
    if (p[k] > hi) hi = p[k];
  }
  if (isnan(p[0])) return WHOLE;
  return iv(lo, hi);
}
static inline Iv isq(Iv a) {
  if (isnai(a)) return WHOLE;
  if (a.lo >= 0) return iv(a.lo * a.lo, a.hi * a.hi);
  if (a.hi <= 0) return iv(a.hi * a.hi, a.lo * a.lo);
  double m = fmax(-a.lo, a.hi);
  Iv r = {0, up(m * m)};
  return r;
}
static inline Iv iinv(Iv a) {
  if (isnai(a)) return WHOLE;
  if (a.lo == 0 && a.hi > 0) { Iv r = {dn(1 / a.hi), INFINITY}; return r; }
  if (a.hi == 0 && a.lo < 0) { Iv r = {-INFINITY, up(1 / a.lo)}; return r; }
  if (a.lo <= 0 && a.hi >= 0) return WHOLE;
  return iv(1 / a.hi, 1 / a.lo);
}
static inline Iv idiv(Iv a, Iv b) {
  if (isnai(a) || isnai(b)) return WHOLE;
  if ((b.lo == 0 && b.hi > 0) || (b.hi == 0 && b.lo < 0)) return imul(a, iinv(b));
  if (b.lo <= 0 && b.hi >= 0) return WHOLE;
  double p[4] = {a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi};
  double lo = p[0], hi = p[0];
  for (int k = 0; k < 4; k++) {
    if (isnan(p[k])) return WHOLE;
    if (p[k] < lo) lo = p[k];
    if (p[k] > hi) hi = p[k];
  }
  return iv(lo, hi);
}
static inline Iv isqrt(Iv a) {
  if (isnai(a)) return WHOLE;
  if (a.hi < 0) return WHOLE;
  Iv r = {a.lo <= 0 ? 0 : fmax(0, dn(sqrt(a.lo))), up(sqrt(a.hi))};
  return r;
}
static inline Iv inonneg(Iv a) {
  if (isnai(a)) { Iv r = {0, INFINITY}; return r; }
  if (a.lo >= 0) return a;
  if (a.hi <= 0) return ipt(0);
  Iv r = {0, a.hi};
  return r;
}
static inline Iv ihull(Iv a, Iv b) { if (isnai(a) || isnai(b)) return WHOLE; Iv r = {fmin(a.lo, b.lo), fmax(a.hi, b.hi)}; return r; }
static inline Iv isel(Iv c, Iv a, Iv b) {
  if (isnai(c)) return ihull(a, b);
  if (c.hi <= 0) return a;
  if (c.lo > 0) return b;
  return ihull(a, b);
}
static inline Iv imeet(Iv a, Iv b) {
  if (isnai(a)) return b;
  if (isnai(b)) return a;
  Iv r = {fmax(a.lo, b.lo), fmin(a.hi, b.hi)};
  return r;
}

/* cos and sin of [x0, x1] (radians), padded. */
static inline Iv icos(double x0, double x1) {
  if (!(x1 - x0 < 6.0)) { Iv r = {-1, 1}; return r; }
  double c0 = cos(x0), c1 = cos(x1);
  double lo = fmin(c0, c1), hi = fmax(c0, c1);
  double k = ceil(x0 / M_PI - 1e-12);
  for (double t = k; t * M_PI <= x1 * (1 + 1e-15) + 1e-15; t += 1) {
    if (fmod(fabs(t), 2) == 0) hi = 1; else lo = -1;
  }
  Iv r = {fmax(-1, lo - 4e-16), fmin(1, hi + 4e-16)};
  return r;
}
static inline Iv isin(double x0, double x1) { return icos(x0 - M_PI / 2, x1 - M_PI / 2); }

static inline Iv run_prog(const AOp *p, int n, const Iv *env, Iv *r) {
  for (int k = 0; k < n; k++) {
    const AOp o = p[k];
    switch (o.k) {
      case 0: r[k] = env[o.a < 6 ? o.a : 2]; break;
      case 1: r[k] = iv((double)o.a / (double)o.b, (double)o.a / (double)o.b); break;
      case 2: r[k] = ineg(r[o.a]); break;
      case 3: r[k] = iadd(r[o.a], r[o.b]); break;
      case 4: r[k] = isub(r[o.a], r[o.b]); break;
      case 5: r[k] = imul(r[o.a], r[o.b]); break;
      case 6: r[k] = isq(r[o.a]); break;
      case 7: r[k] = iinv(r[o.a]); break;
      case 8: r[k] = idiv(r[o.a], r[o.b]); break;
      case 9: r[k] = isqrt(r[o.a]); break;
      case 10: r[k] = inonneg(r[o.a]); break;
      default: r[k] = isel(r[o.a], r[o.b], r[o.c]); break;
    }
  }
  return r[n - 1];
}

/* Upper end of the leaf value T + F (R - T) over the parameter box and the (u,v) box, as in
 * Leaf.v leafValue; INFINITY when the programs give no finite bound. */
static inline double leaf_upper(int iso, Iv mu, Iv al, Iv eta, double floor_lo,
                                double a, double b, double c, double d) {
  Iv r[128], h[3], env[6], st[6];
  double x0 = dn(2 * M_PI * a), x1 = up(2 * M_PI * b);
  env[0] = mu; env[1] = al; env[2] = eta; env[3] = iv(c, d);
  env[4] = icos(x0, x1); env[5] = isin(x0, x1);
  /* CoqInterval's cos is wider than this enclosure on boxes ending at u = 1 (angle 2π). */
  if (b >= 1) { env[4].lo = -1; env[4].hi = 1; }
  run_prog(halfProg, halfLen, env, r);
  h[0] = r[half0Root]; h[1] = r[half1Root]; h[2] = r[half2Root];
  st[0] = mu; st[1] = al; st[2] = eta; st[3] = h[0]; st[4] = h[1]; st[5] = h[2];
  Iv unit = {0, 1};
  run_prog(fresnelProg, fresnelLen, st, r);
  Iv fl = {floor_lo, INFINITY};
  Iv F = imeet(imeet(unit, fl), r[fresnelRoot]);
  Iv R, T;
  if (iso) {
    run_prog(isoRProg, isoRLen, st, r); R = imeet(unit, r[isoRRoot]);
    run_prog(isoTProg, isoTLen, st, r); T = imeet(unit, r[isoTRoot]);
  } else {
    run_prog(anisoRProg, anisoRLen, st, r); R = imeet(unit, r[anisoRRoot]);
    run_prog(anisoTProg, anisoTLen, st, r); T = imeet(unit, r[anisoTRoot]);
  }
  if (bad(F) || bad(R) || bad(T)) return INFINITY;
  double ru = R.hi, tu = T.hi, diff = up(ru - tu);
  double v = diff >= 0 ? up(tu + up(F.hi * diff)) : up(tu + up(F.lo * diff));
  return isfinite(v) ? v : INFINITY;
}

/* Upper end of the reflection leaf value F R (Schlick F, the eta slot holds f0), as Rocq
 * evaluates it in ReflCell.v: Leaf.v leafValue with the Schlick and zero programs. */
static inline double leaf_refl_upper(int iso, Iv mu, Iv al, Iv f0, double a, double b, double c, double d) {
  Iv r[128], env[6], st[6];
  double x0 = dn(2 * M_PI * a), x1 = up(2 * M_PI * b);
  env[0] = mu; env[1] = al; env[2] = f0; env[3] = iv(c, d);
  env[4] = icos(x0, x1); env[5] = isin(x0, x1);
  if (b >= 1) { env[4].lo = -1; env[4].hi = 1; }
  run_prog(halfProg, halfLen, env, r);
  st[0] = mu; st[1] = al; st[2] = f0; st[3] = r[half0Root]; st[4] = r[half1Root]; st[5] = r[half2Root];
  Iv unit = {0, 1};
  run_prog(schlickProg, schlickLen, st, r);
  Iv F = imeet(unit, r[schlickRoot]);
  Iv R;
  if (iso) { run_prog(isoRProg, isoRLen, st, r); R = imeet(unit, r[isoRRoot]); }
  else { run_prog(anisoRProg, anisoRLen, st, r); R = imeet(unit, r[anisoRRoot]); }
  if (bad(F) || bad(R)) return INFINITY;
  double v = up(F.hi * R.hi);
  return isfinite(v) ? v : INFINITY;
}

/* Response value T + F (R - T) for a half-vector interval h (unit vectors), as in leafValue. */
static inline Iv response_of_half(int iso, Iv mu, Iv al, Iv eta, double floor_lo, const Iv *h) {
  Iv r[128], st[6];
  st[0] = mu; st[1] = al; st[2] = eta; st[3] = h[0]; st[4] = h[1]; st[5] = h[2];
  Iv unit = {0, 1};
  run_prog(fresnelProg, fresnelLen, st, r);
  Iv fl = {floor_lo, INFINITY};
  Iv F = imeet(imeet(unit, fl), r[fresnelRoot]);
  Iv R, T;
  if (iso) {
    run_prog(isoRProg, isoRLen, st, r); R = imeet(unit, r[isoRRoot]);
    run_prog(isoTProg, isoTLen, st, r); T = imeet(unit, r[isoTRoot]);
  } else {
    run_prog(anisoRProg, anisoRLen, st, r); R = imeet(unit, r[anisoRRoot]);
    run_prog(anisoTProg, anisoTLen, st, r); T = imeet(unit, r[anisoTRoot]);
  }
  if (bad(F) || bad(R) || bad(T)) return WHOLE;
  double ru = R.hi, tu = T.hi, diff = up(ru - tu);
  double v = diff >= 0 ? up(tu + up(F.hi * diff)) : up(tu + up(F.lo * diff));
  Iv out = {0, v};
  return out;
}

/* Half-vector (slope) map: x in [a,b], y in [c,d]; w = πx/2, φ = 2πy,
 * m = (α sin w cos φ, α sin w sin φ, cos w) / ρ, ρ = sqrt(cos² w + α² sin² w), weight
 * W = π/(μ+λ_v) · max(0, 2 s α sin² w cos φ + μ sin 2w) with s = sqrt(1-μ²).
 * Returns an upper bound of W · (T + F (R - T)) over the boxes; INFINITY if none. */
static inline double leaf_upper_h(Iv mu, Iv al, Iv eta, double floor_lo,
                                  double a, double b, double c, double d) {
  Iv unit = {0, 1};
  Iv sw = imeet(unit, isin(dn(M_PI / 2 * a), up(M_PI / 2 * b)));
  Iv cw = imeet(unit, icos(dn(M_PI / 2 * a), up(M_PI / 2 * b)));
  Iv cp = icos(dn(2 * M_PI * c), up(2 * M_PI * d));
  Iv sp = isin(dn(2 * M_PI * c), up(2 * M_PI * d));
  if (d >= 1) { cp.lo = -1; cp.hi = 1; }
  Iv rho = isqrt(iadd(isq(cw), imul(isq(al), isq(sw))));
  Iv asw = imul(al, sw);
  Iv m1 = {-1, 1};
  Iv h[3];
  h[0] = imeet(m1, idiv(imul(asw, cp), rho));
  h[1] = imeet(m1, idiv(imul(asw, sp), rho));
  h[2] = imeet(unit, idiv(cw, rho));
  Iv one = {1, 1};
  Iv s = isqrt(isub(one, isq(mu)));
  Iv two = {2, 2};
  Iv q = inonneg(iadd(imul(imul(imul(two, s), al), imul(isq(sw), cp)), imul(imul(two, mu), imul(sw, cw))));
  Iv a2 = isq(al);
  Iv lam = isqrt(iadd(a2, imul(isub(one, a2), isq(mu))));
  Iv pi = iv(M_PI, M_PI);
  Iv W = imul(idiv(pi, iadd(mu, lam)), q);
  if (bad(W)) return INFINITY;
  if (W.hi <= 0) return 0; /* back-facing: the integrand is zero */
  /* On facing normals the response lies in [0,1]; where the programs give no bound (the box
   * straddles the visibility boundary), use 1. */
  Iv V = response_of_half(1, mu, al, eta, floor_lo, h);
  double vh = bad(V) || V.hi > 1 ? 1 : V.hi;
  double v = up(W.hi * vh);
  return isfinite(v) ? v : INFINITY;
}

/* run_prog over an 8-slot environment (Rocq env8: variables past 7 read η). */
static inline Iv run_prog8(const AOp *p, int n, const Iv *env, Iv *r) {
  for (int k = 0; k < n; k++) {
    const AOp o = p[k];
    switch (o.k) {
      case 0: r[k] = env[o.a < 8 ? o.a : 2]; break;
      case 1: r[k] = iv((double)o.a / (double)o.b, (double)o.a / (double)o.b); break;
      case 2: r[k] = ineg(r[o.a]); break;
      case 3: r[k] = iadd(r[o.a], r[o.b]); break;
      case 4: r[k] = isub(r[o.a], r[o.b]); break;
      case 5: r[k] = imul(r[o.a], r[o.b]); break;
      case 6: r[k] = isq(r[o.a]); break;
      case 7: r[k] = iinv(r[o.a]); break;
      case 8: r[k] = idiv(r[o.a], r[o.b]); break;
      case 9: r[k] = isqrt(r[o.a]); break;
      case 10: r[k] = inonneg(r[o.a]); break;
      default: r[k] = isel(r[o.a], r[o.b], r[o.c]); break;
    }
  }
  return r[n - 1];
}

/* LeafH.v safeMeet: the intersection, or a when it is empty. */
static inline Iv smeet(Iv a, Iv b) {
  Iv m = imeet(a, b);
  return m.lo > m.hi ? a : m;
}

/* Upper end of the half-map leaf value W (T + F (R - T)) over the parameter box and the (x,y)
 * box, as in LeafH.v leafValueH (w = πx/2, φ = 2πy - π, slot 7 = π); INFINITY when the
 * programs give no finite bound. */
static inline double leaf_upper_hm(Iv mu, Iv al, Iv eta, double floor_lo,
                                   double a, double b, double c, double d) {
  Iv g[128], r[128], env[8], st[6];
  double w0 = dn(M_PI / 2 * a), w1 = up(M_PI / 2 * b);
  double p0 = dn(dn(2 * M_PI * c) - M_PI), p1 = up(up(2 * M_PI * d) - M_PI);
  env[0] = mu; env[1] = al; env[2] = eta;
  env[3] = icos(w0, w1); env[4] = isin(w0, w1);
  env[5] = icos(p0, p1); env[6] = isin(p0, p1);
  env[7] = iv(dn(M_PI), up(M_PI));
  run_prog8(hmapProg, hmapLen, env, g);
  st[0] = mu; st[1] = al; st[2] = eta;
  st[3] = g[hmap0Root]; st[4] = g[hmap1Root]; st[5] = g[hmap2Root];
  Iv unit = {0, 1};
  run_prog(fresnelProg, fresnelLen, st, r);
  Iv fl = {floor_lo, INFINITY};
  Iv F = smeet(smeet(unit, r[fresnelRoot]), fl);
  run_prog(isoRProg, isoRLen, st, r); Iv R = smeet(unit, r[isoRRoot]);
  run_prog(isoTProg, isoTLen, st, r); Iv T = smeet(unit, r[isoTRoot]);
  if (bad(F) || bad(R) || bad(T)) return INFINITY;
  Iv ru = iv(R.hi, R.hi), tu = iv(T.hi, T.hi);
  Iv inner = iadd(tu, imul(F, isub(ru, tu)));
  Iv v = imul(g[hmapWRoot], inner);
  if (bad(v) || !isfinite(v.hi)) return INFINITY;
  return v.hi;
}
