/* Feasibility gate (untrusted): per cell, the fewest leaves that certify the installed entry
 * with a parameter tree (μ/α/η halving, depth <= PDEPTH) whose leaves use the VNDF (u,v) map or
 * the half-vector (x,y) map, each with its own greedy refinement and leaf budget.
 *
 * Input (stdin): "e etaLo etaHi budget pdepth maps" then "j i upper" lines.
 *   maps: 1 VNDF only, 2 half only, 3 both.
 * Output: "C e j i leaves nparam vndfLeaves halfLeaves" or "F e j i bestGap".
 * Usage: gate THREADS < input
 */
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "dual.h"

#define N 64
#define GRID 1099511627776.0
#define MAXDEPTH 16

static int E, BUDGET, PDEPTH, MAPS, CENTRED;
static double ETALO, ETAHI, FLOOR;
static double UPPER[N][N];
static pthread_mutex_t OUT = PTHREAD_MUTEX_INITIALIZER;

typedef struct { double a, b, c, d, U, gap, lb; int ea, eb; } Node;
typedef struct { Node *n; int len, cap; int *h, hl, hc; Iv mu, al, eta; int half; } Tree;

static double grid_up(double v) {
  if (!isfinite(v)) return INFINITY;
  return (ceil((v + 1e-10) * GRID) + 1) / GRID;
}

static double bound(Tree *t, Iv mu, Iv al, Iv eta, double fl, double a, double b, double c, double d) {
  if (CENTRED && mu.lo < mu.hi + 0) {
    double v = leaf_upper_c(t->half, mu, al, eta, fl, a, b, c, d);
    return !t->half && v > 1 ? 1 : v;
  }
  if (t->half) return leaf_upper_h(mu, al, eta, fl, a, b, c, d);
  double v = leaf_upper(mu.hi <= 1 && d < 1, mu, al, eta, fl, a, b, c, d);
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
static int add(Tree *t, double a, double b, double c, double d, int ea, int eb, double *lb) {
  if (t->len == t->cap) { t->cap = t->cap ? 2 * t->cap : 1024; t->n = realloc(t->n, t->cap * sizeof(Node)); }
  Node *x = &t->n[t->len];
  x->a = a; x->b = b; x->c = c; x->d = d; x->ea = ea; x->eb = eb;
  x->U = grid_up(bound(t, t->mu, t->al, t->eta, FLOOR, a, b, c, d));
  double um = (a + b) / 2, vm = (c + d) / 2;
  double p = bound(t, ipt((t->mu.lo + t->mu.hi) / 2), ipt((t->al.lo + t->al.hi) / 2),
                   ipt((t->eta.lo + t->eta.hi) / 2), 0, um, um, vm, vm);
  if (!isfinite(p)) p = 0;
  double area = (b - a) * (d - c);
  x->gap = isfinite(x->U) ? area * (x->U - p) : 1e300;
  if (x->gap < 0) x->gap = 0;
  *lb = x->lb = area * p;
  return t->len++;
}

/* Refine until the total is <= target; returns leaves, or -1 with *gapout = total - target. */
static int refine(Tree *t, double target, int budget, double *gapout) {
  t->len = 0; t->hl = 0;
  double lb;
  add(t, 0, 1, 0, 1, 0, 0, &lb);
  hpush(t, 0);
  double fsum = 0; /* sum of area * U over finite leaves */
  int ninf = 0, leaves = 1;
  if (isfinite(t->n[0].U)) fsum = t->n[0].U; else ninf = 1;
  for (;;) {
    double total = ninf ? INFINITY : fsum;
    if (total <= target) return leaves;
    if (leaves >= budget || (leaves >= 64 && lb > target)) { *gapout = total - target; return -1; }
    int k;
    do k = hpop(t);
    while (k >= 0 && t->n[k].ea >= MAXDEPTH && t->n[k].eb >= MAXDEPTH);
    if (k < 0) { *gapout = total - target; return -1; }
    Node x = t->n[k];
    double area = (x.b - x.a) * (x.d - x.c), l1, l2, lx;
    double um = (x.a + x.b) / 2, vm = (x.c + x.d) / 2;
    lx = x.lb; (void)um; (void)vm;
    int su = x.ea < MAXDEPTH && (x.eb >= MAXDEPTH || x.ea <= x.eb);
    int k1, k2;
    if (su) {
      double m = (x.a + x.b) / 2;
      k1 = add(t, x.a, m, x.c, x.d, x.ea + 1, x.eb, &l1); k2 = add(t, m, x.b, x.c, x.d, x.ea + 1, x.eb, &l2);
    } else {
      double m = (x.c + x.d) / 2;
      k1 = add(t, x.a, x.b, x.c, m, x.ea, x.eb + 1, &l1); k2 = add(t, x.a, x.b, m, x.d, x.ea, x.eb + 1, &l2);
    }
    if (isfinite(x.U)) fsum -= area * x.U; else ninf--;
    for (int q = 0; q < 2; q++) {
      Node *y = &t->n[q ? k2 : k1];
      if (isfinite(y->U)) fsum += area / 2 * y->U; else ninf++;
    }
    /* the lower estimate: replace the parent's centre estimate by the children's */
    lb += l1 + l2 - lx;
    hpush(t, k1); hpush(t, k2);
    leaves++;
  }
}

typedef struct { int leaves, nparam, lv, lh; double gap; } Res;

static Res cell(Tree *t, Iv mu, Iv al, Iv eta, double target, int pd) {
  Res best = {-1, 0, 0, 0, 1e300};
  for (int m = 0; m < 2; m++) {
    if (!(MAPS & (1 << m))) continue;
    t->half = m; t->mu = mu; t->al = al; t->eta = eta;
    double g;
    int l = refine(t, target, BUDGET, &g);
    if (l >= 0 && (best.leaves < 0 || l < best.leaves)) {
      best.leaves = l; best.nparam = 1; best.lv = m ? 0 : l; best.lh = m ? l : 0; best.gap = 0;
    } else if (l < 0 && best.leaves < 0 && g < best.gap) best.gap = g;
  }
  if (best.leaves >= 0 || pd >= PDEPTH) return best;
  /* split the parameter box: μ, α, then η */
  Iv a1 = mu, a2 = mu, b1 = al, b2 = al, c1 = eta, c2 = eta;
  int dim = pd % 3;
  if (dim == 0) { double m = (mu.lo + mu.hi) / 2; a1.hi = m; a2.lo = m; }
  else if (dim == 1) { double m = (al.lo + al.hi) / 2; b1.hi = m; b2.lo = m; }
  else { double m = (eta.lo + eta.hi) / 2; c1.hi = m; c2.lo = m; }
  Res r1 = cell(t, a1, b1, c1, target, pd + 1);
  if (r1.leaves < 0) return r1;
  Res r2 = cell(t, a2, b2, c2, target, pd + 1);
  if (r2.leaves < 0) return r2;
  Res r = {r1.leaves + r2.leaves, r1.nparam + r2.nparam, r1.lv + r2.lv, r1.lh + r2.lh, 0};
  return r;
}

static int NEXT = 0;
static pthread_mutex_t Q = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
  (void)arg;
  Tree t = {0};
  for (;;) {
    pthread_mutex_lock(&Q);
    int k = NEXT++;
    pthread_mutex_unlock(&Q);
    if (k >= N * N) break;
    int j = k / N, i = k % N;
    if (!(UPPER[j][i] > 0)) continue;
    Res r = cell(&t, iv(i / 64.0, (i + 1) / 64.0), iv(j / 64.0, (j + 1) / 64.0), iv(ETALO, ETAHI),
                 UPPER[j][i] - 1e-9, 0);
    pthread_mutex_lock(&OUT);
    if (r.leaves >= 0) printf("C %d %d %d %d %d %d %d\n", E, j, i, r.leaves, r.nparam, r.lv, r.lh);
    else printf("F %d %d %d %.6g\n", E, j, i, r.gap);
    fflush(stdout);
    pthread_mutex_unlock(&OUT);
  }
  free(t.n); free(t.h);
  return NULL;
}

int main(int argc, char **argv) {
  int threads = argc > 1 ? atoi(argv[1]) : 1;
  CENTRED = getenv("GATE_CENTRED") != NULL;
  if (scanf("%d %lf %lf %d %d %d", &E, &ETALO, &ETAHI, &BUDGET, &PDEPTH, &MAPS) != 6) return 2;
  int j, i;
  double u;
  while (scanf("%d %d %lf", &j, &i, &u) == 3)
    if (j > 0 && i > 0) UPPER[j][i] = u;
  double lo = ETALO, hi = ETAHI;
  FLOOR = 0;
  if (1 <= lo) FLOOR = (lo - 1) / (hi + 1) * ((lo - 1) / (hi + 1)) / 2;
  else if (0 <= hi && hi <= 1) FLOOR = (1 - hi) / (hi + 1) * ((1 - hi) / (hi + 1)) / 2;
  FLOOR = FLOOR * (1 - 1e-12);
  pthread_t th[64];
  if (threads > 64) threads = 64;
  for (int k = 0; k < threads; k++) pthread_create(&th[k], NULL, worker, NULL);
  for (int k = 0; k < threads; k++) pthread_join(th[k], NULL);
  return 0;
}
