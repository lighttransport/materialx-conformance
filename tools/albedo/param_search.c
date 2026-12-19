/* Untrusted parameter-tree search for albedo certificates (cells the region search misses).
 *
 * A cell's parameter box is halved in μ, α, η (in that order by depth, up to PDEPTH); each piece
 * is refined with the VNDF (u,v) map (Leaf.v leafValue) or the half-vector (x,y) map (LeafH.v
 * leafValueH), keeping the map with fewer leaves. Rocq's paramCheck and Lean re-check everything.
 *
 * Input (stdin): "e etaLo etaHi budget pdepth raise" then "j i upper [plan]" lines; a plan
 * ("S0,W,H": preorder splits and piece maps, from an earlier run) is followed without search.
 * Output:
 *   P e j i leaves : TOKENS     a certificate; TOKENS in preorder:
 *                               "S k" parameter split in dimension k (0 μ, 1 α, 2 η),
 *                               "W" / "H" a VNDF / half-map piece followed by its tree:
 *                               "U n e" / "V n e" (split at n/2^e), "L n" / "K n" (leaf n/2^40,
 *                               isotropic / anisotropic programs), "A" (unit)
 *   F e j i best                no certificate; with raise = 1, best is the smallest bound the
 *                               search reaches (max over pieces), else 0
 * Usage: param_search THREADS < input
 */
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ival.h"

#define N 64
#define GRID 1099511627776.0 /* 2^40 */
#define MAXDEPTH 16
/* -DREFL: LightBSDF reflection leaves (ReflCell.v): Schlick Fresnel with f0 in the η slot, no
 * transmission, the VNDF map only, and parameter splits in μ and α only. */
#ifdef REFL
#define NMAPS 1
#define NDIMS 2
#define NMU 128 /* μ columns: cell i is [i/128, (i+1)/128] */
#else
#define NMAPS 2
#define NDIMS 3
#define NMU N
#endif

static int E, BUDGET, PDEPTH, RAISE;
static double ETALO, ETAHI, FLOOR;
/* slack added to every leaf bound; ALBEDO_PAD widens it for a cell Rocq's intervals reject */
static double PAD = 1e-10;
static double UPPER[N][NMU];
static char *PLAN[N][NMU]; /* optional: preorder "S0,W,H,..." (S split, W VNDF, H half) */
static pthread_mutex_t OUT = PTHREAD_MUTEX_INITIALIZER;

typedef struct {
  double a, b, c, d, U, gap, lb;
  int ea, eb, split, l, r, qe, iso;
  long long q;
} Node;
typedef struct { Node *n; int len, cap; int *h, hl, hc; Iv mu, al, eta; int half; } Tree;
typedef struct { char *s; size_t len, cap; } Buf;

static void put(Buf *b, const char *t) {
  size_t m = strlen(t);
  if (b->len + m + 1 > b->cap) { b->cap = 2 * b->cap + m + 64; b->s = realloc(b->s, b->cap); }
  memcpy(b->s + b->len, t, m + 1);
  b->len += m;
}

static double grid_up(double v) {
  if (!isfinite(v)) return INFINITY;
  return (ceil((v + PAD) * GRID) + 1) / GRID;
}

/* The leaf bound; for VNDF leaves the isotropic programs are allowed when d < 1 (every cell has
 * μ <= 1: the padded μ interval may end one ulp above 1), and the smaller bound is kept. */
static double bound(Tree *t, Iv mu, Iv al, Iv eta, double fl, double a, double b, double c, double d, int *iso) {
  *iso = 0;
#ifdef REFL
  (void)t; (void)fl;
  double v = leaf_refl_upper(0, mu, al, eta, a, b, c, d);
  if (d < 1 && mu.hi <= 1) {
    double w = leaf_refl_upper(1, mu, al, eta, a, b, c, d);
#else
  if (t->half) { *iso = 1; return leaf_upper_hm(mu, al, eta, fl, a, b, c, d); }
  double v = leaf_upper(0, mu, al, eta, fl, a, b, c, d);
  if (d < 1) {
    double w = leaf_upper(1, mu, al, eta, fl, a, b, c, d);
#endif
    if (!(v <= w)) { v = w; *iso = 1; }
  }
  return v > 1 ? 1 : v;
}

static void hpush(Tree *t, int k) {
  if (t->hl == t->hc) { t->hc = t->hc ? 2 * t->hc : 1024; t->h = realloc(t->h, t->hc * sizeof(int)); }
  int i = t->hl++;
  while (i > 0) { int p = (i - 1) / 2; if (t->n[t->h[p]].gap >= t->n[k].gap) break; t->h[i] = t->h[p]; i = p; }
  t->h[i] = k;
}
static int hpop(Tree *t) {
  if (!t->hl) return -1;
  int top = t->h[0], last = t->h[--t->hl], i = 0;
  for (;;) {
    int c = 2 * i + 1;
    if (c >= t->hl) break;
    if (c + 1 < t->hl && t->n[t->h[c + 1]].gap > t->n[t->h[c]].gap) c++;
    if (t->n[t->h[c]].gap <= t->n[last].gap) break;
    t->h[i] = t->h[c]; i = c;
  }
  if (t->hl) t->h[i] = last;
  return top;
}
static int add(Tree *t, double a, double b, double c, double d, int ea, int eb) {
  if (t->len == t->cap) { t->cap = t->cap ? 2 * t->cap : 1024; t->n = realloc(t->n, t->cap * sizeof(Node)); }
  Node *x = &t->n[t->len];
  memset(x, 0, sizeof *x);
  x->a = a; x->b = b; x->c = c; x->d = d; x->ea = ea; x->eb = eb;
  x->U = grid_up(bound(t, t->mu, t->al, t->eta, FLOOR, a, b, c, d, &x->iso));
  double um = (a + b) / 2, vm = (c + d) / 2;
  int iso;
  double p = bound(t, ipt((t->mu.lo + t->mu.hi) / 2), ipt((t->al.lo + t->al.hi) / 2),
                   ipt((t->eta.lo + t->eta.hi) / 2), 0, um, um, vm, vm, &iso);
  if (!isfinite(p)) p = 0;
  double area = (b - a) * (d - c);
  x->gap = isfinite(x->U) ? area * (x->U - p) : 1e300;
  if (x->gap < 0) x->gap = 0;
  x->lb = area * p;
  return t->len++;
}

/* Refine until the total is <= target. Returns the leaf count, or -1; *total is the bound reached. */
static int refine(Tree *t, double target, int budget, double *total) {
  t->len = 0; t->hl = 0;
  add(t, 0, 1, 0, 1, 0, 0);
  hpush(t, 0);
  double fsum = 0, lb = t->n[0].lb;
  int ninf = 0, leaves = 1;
  if (isfinite(t->n[0].U)) fsum = t->n[0].U; else ninf = 1;
  for (;;) {
    *total = ninf ? INFINITY : fsum;
    if (*total <= target) return leaves;
    /* the centre estimates sum to a guess of the integral: past the target, give up
     * (not in raise mode, which wants the bound the budget reaches) */
    if (leaves >= budget || (!RAISE && leaves >= 64 && lb > target)) return -1;
    int k;
    do k = hpop(t);
    while (k >= 0 && t->n[k].ea >= MAXDEPTH && t->n[k].eb >= MAXDEPTH);
    if (k < 0) return -1;
    Node x = t->n[k];
    double area = (x.b - x.a) * (x.d - x.c);
    int su = x.ea < MAXDEPTH && (x.eb >= MAXDEPTH || x.ea <= x.eb);
    int k1, k2;
    if (su) {
      double m = (x.a + x.b) / 2;
      k1 = add(t, x.a, m, x.c, x.d, x.ea + 1, x.eb); k2 = add(t, m, x.b, x.c, x.d, x.ea + 1, x.eb);
      t->n[k].qe = x.ea + 1; t->n[k].q = llround(m * ldexp(1, x.ea + 1)); t->n[k].split = 1;
    } else {
      double m = (x.c + x.d) / 2;
      k1 = add(t, x.a, x.b, x.c, m, x.ea, x.eb + 1); k2 = add(t, x.a, x.b, m, x.d, x.ea, x.eb + 1);
      t->n[k].qe = x.eb + 1; t->n[k].q = llround(m * ldexp(1, x.eb + 1)); t->n[k].split = 2;
    }
    /* interval bounds are not monotone under subdivision: a split that makes the box worse is
     * undone, and the box stays a leaf */
    double after = area / 2 * (t->n[k1].U + t->n[k2].U);
    if (isfinite(x.U) && !(after <= area * x.U)) {
      t->len -= 2;
      t->n[k].split = 0;
      continue;
    }
    t->n[k].l = k1; t->n[k].r = k2;
    if (isfinite(x.U)) fsum -= area * x.U; else ninf--;
    for (int q = 0; q < 2; q++) {
      Node *y = &t->n[q ? k2 : k1];
      if (isfinite(y->U)) fsum += area / 2 * y->U; else ninf++;
    }
    lb += t->n[k1].lb + t->n[k2].lb - x.lb;
    hpush(t, k1); hpush(t, k2);
    leaves++;
  }
}

static void emit(Tree *t, int k, Buf *b) {
  Node *x = &t->n[k];
  char tmp[64];
  if (x->split) snprintf(tmp, sizeof tmp, "%c %lld %d ", x->split == 1 ? 'U' : 'V', x->q, x->qe);
  else if (!t->half && x->U >= 1) snprintf(tmp, sizeof tmp, "A ");
  else snprintf(tmp, sizeof tmp, "%c %.0f ", x->iso ? 'L' : 'K', x->U * GRID);
  put(b, tmp);
  if (x->split) { emit(t, x->l, b); emit(t, x->r, b); }
}

typedef struct { int leaves; double best; } Res;

/* Certify the box; on success append its tokens to *out. best: the bound the search reaches. */
static Res cell(Tree *t, Iv mu, Iv al, Iv eta, double target, int pd, Buf *out, const char **plan) {
  Res res = {-1, INFINITY};
  int bestmap = -1, bestl = 0;
  int only = -1; /* with a plan: the map of this piece, or 2 for a split */
  if (plan && *plan) {
    only = **plan == 'S' ? 2 : **plan == 'H';
    *plan += **plan == 'S' ? 2 : 1;
    if (**plan == ',') (*plan)++;
  }
  for (int m = 0; m < NMAPS && only != 2; m++) {
    if (only >= 0 && m != only) continue;
    t->half = m; t->mu = mu; t->al = al; t->eta = eta;
    double tot;
    int l = refine(t, target, BUDGET, &tot);
    if (tot < res.best) res.best = tot;
    if (l >= 0 && (bestmap < 0 || l < bestl)) { bestmap = m; bestl = l; }
  }
  if (bestmap >= 0) {
    /* rebuild the chosen tree and emit it */
    t->half = bestmap; t->mu = mu; t->al = al; t->eta = eta;
    double tot;
    refine(t, target, BUDGET, &tot);
    put(out, bestmap ? "H " : "W ");
    emit(t, 0, out);
    res.leaves = bestl;
    return res;
  }
  if (pd >= PDEPTH || (only >= 0 && only != 2)) return res;
  Iv a1 = mu, a2 = mu, b1 = al, b2 = al, c1 = eta, c2 = eta;
  int dim = pd % NDIMS;
  if (dim == 0) { double m = (mu.lo + mu.hi) / 2; a1.hi = m; a2.lo = m; }
  else if (dim == 1) { double m = (al.lo + al.hi) / 2; b1.hi = m; b2.lo = m; }
  else { double m = (eta.lo + eta.hi) / 2; c1.hi = m; c2.lo = m; }
  size_t mark = out->len;
  char tmp[16];
  snprintf(tmp, sizeof tmp, "S %d ", dim);
  put(out, tmp);
  Res r1 = cell(t, a1, b1, c1, target, pd + 1, out, plan);
  if (r1.leaves < 0 && !RAISE) { out->len = mark; out->s[mark] = 0; return res; }
  Res r2 = cell(t, a2, b2, c2, target, pd + 1, out, plan);
  double split_best = r1.best > r2.best ? r1.best : r2.best;
  if (split_best < res.best) res.best = split_best;
  if (r1.leaves >= 0 && r2.leaves >= 0) { res.leaves = r1.leaves + r2.leaves; return res; }
  out->len = mark; out->s[mark] = 0;
  return res;
}

static int NEXT = 0;
static pthread_mutex_t Q = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
  (void)arg;
  Tree t = {0};
  Buf out = {0};
  for (;;) {
    pthread_mutex_lock(&Q);
    int k = NEXT++;
    pthread_mutex_unlock(&Q);
    if (k >= N * NMU) break;
    int j = k / NMU, i = k % NMU;
    if (!(UPPER[j][i] > 0)) continue;
    out.len = 0; put(&out, "");
    /* the box as the checker sees it: η halving is over the slab's own ends */
    const char *plan = PLAN[j][i];
#ifdef SKIN_GRAZING
    /* i = 1 is the original strip box; i = 4..10 are the low-roughness extension boxes. */
    Iv view = i == 1 ? iv(1.0 / 16384, 1.0 / 32)
                     : iv(i / (double)NMU, (i + 1) / (double)NMU);
#else
    Iv view = iv(i / (double)NMU, (i + 1) / (double)NMU);
#endif
    Res r = cell(&t, view, iv(j / 64.0, (j + 1) / 64.0), iv(ETALO, ETAHI),
                 UPPER[j][i] - 1e-9, 0, &out, plan ? &plan : NULL);
    pthread_mutex_lock(&OUT);
    if (r.leaves >= 0) printf("P %d %d %d %d : %s\n", E, j, i, r.leaves, out.s);
    else printf("F %d %d %d %.12g\n", E, j, i, RAISE ? r.best : 0.0);
    fflush(stdout);
    pthread_mutex_unlock(&OUT);
  }
  free(t.n); free(t.h); free(out.s);
  return NULL;
}

int main(int argc, char **argv) {
  int threads = argc > 1 ? atoi(argv[1]) : 1;
  if (getenv("ALBEDO_PAD")) PAD = atof(getenv("ALBEDO_PAD"));
  if (scanf("%d %lf %lf %d %d %d", &E, &ETALO, &ETAHI, &BUDGET, &PDEPTH, &RAISE) != 6) return 2;
  char line[4096];
  while (fgets(line, sizeof line, stdin)) {
    int j, i, n = 0;
    double u;
    char plan[4096];
    if (sscanf(line, "%d %d %lf %n", &j, &i, &u, &n) < 3 || j <= 0 || i <= 0 || j >= N || i >= NMU) continue;
    UPPER[j][i] = u;
    if (sscanf(line + n, "%4095s", plan) == 1) PLAN[j][i] = strdup(plan);
  }
  double lo = ETALO, hi = ETAHI;
  FLOOR = 0;
  if (1 <= lo) FLOOR = (lo - 1) / (hi + 1) * ((lo - 1) / (hi + 1)) / 2;
  else if (0 <= hi && hi <= 1) FLOOR = (1 - hi) / (hi + 1) * ((1 - hi) / (hi + 1)) / 2;
  FLOOR = FLOOR * (1 - 1e-12);
#ifdef REFL
  FLOOR = 0;
#endif
  pthread_t th[64];
  if (threads > 64) threads = 64;
  for (int k = 0; k < threads; k++) pthread_create(&th[k], NULL, worker, NULL);
  for (int k = 0; k < threads; k++) pthread_join(th[k], NULL);
  return 0;
}
