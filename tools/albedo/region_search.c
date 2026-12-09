/* Untrusted region search for albedo certificates.
 *
 * Input (stdin), one η slab:
 *   e etaLo etaHi budget_per_cell max_budget tile
 *   j i upper            (one line per useful cell, upper as a double)
 * Output (stdout):
 *   R e jlo jhi ilo ihi nleaves total minupper : TOKENS
 *   F e j i               (a cell no region could certify)
 * TOKENS: preorder tree, "U n e" / "V n e" (split at n/2^e), "L n" (leaf bound n/2^40),
 * "A" (unit leaf). A region is the parameter box μ ∈ [ilo/64,(ihi+1)/64],
 * α ∈ [jlo/64,(jhi+1)/64], η ∈ [etaLo, etaHi]; its tree bound must be at most the installed
 * entry of every useful cell inside. Rocq and Lean re-check everything.
 * Usage: region_search THREADS < input > output
 */
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ival.h"

#define N 64
#define GRID 1099511627776.0 /* 2^40 */
#define MAXDEPTH 14

static int E;
static double ETALO, ETAHI, FLOOR;
static double UPPER[N][N]; /* 0 when the cell is not useful */
static int DONE[N][N];
static double PER_CELL;
static int MAX_BUDGET, TILE;
static pthread_mutex_t OUT = PTHREAD_MUTEX_INITIALIZER;

typedef struct {
  double a, b, c, d; /* box */
  int ea, eb;        /* dyadic exponents of the u and v widths */
  double U;          /* gridded bound (1 for a unit leaf) */
  double gap;        /* area * (U - point estimate) */
  double lb;         /* area * point estimate */
  int split;         /* 0 leaf, 1 u, 2 v */
  int l, r;
  long long q;       /* split numerator over 2^qe */
  int qe;
} Node;

typedef struct {
  Node *n;
  int len, cap;
  int *heap, hlen, hcap; /* max-heap of leaf indices by gap */
  Iv mu, al, eta;
  double muhi;
} Tree;

static double grid_up(double v) {
  if (!(v < 1)) return 1;
  double n = ceil((v + 1e-10) * GRID) + 1;
  return n / GRID >= 1 ? 1 : n / GRID;
}

static int add_node(Tree *t, double a, double b, double c, double d, int ea, int eb) {
  if (t->len == t->cap) {
    t->cap = t->cap ? 2 * t->cap : 1024;
    t->n = realloc(t->n, t->cap * sizeof(Node));
  }
  Node *x = &t->n[t->len];
  memset(x, 0, sizeof *x);
  x->a = a; x->b = b; x->c = c; x->d = d; x->ea = ea; x->eb = eb;
  int iso = t->muhi <= 1 && d < 1;
  x->U = grid_up(leaf_upper(iso, t->mu, t->al, t->eta, FLOOR, a, b, c, d));
  /* point estimate at the box centres: a lower guess of the true leaf maximum */
  Iv pm = ipt((t->mu.lo + t->mu.hi) / 2), pa = ipt((t->al.lo + t->al.hi) / 2);
  Iv pe = ipt((t->eta.lo + t->eta.hi) / 2);
  double um = (a + b) / 2, vm = (c + d) / 2;
  double p = leaf_upper(iso, pm, pa, pe, 0, um, um, vm, vm);
  if (!(p < 1)) p = 1;
  x->gap = (b - a) * (d - c) * (x->U - p);
  x->lb = (b - a) * (d - c) * p;
  if (x->gap < 0) x->gap = 0;
  return t->len++;
}

static void hpush(Tree *t, int k) {
  if (t->hlen == t->hcap) {
    t->hcap = t->hcap ? 2 * t->hcap : 1024;
    t->heap = realloc(t->heap, t->hcap * sizeof(int));
  }
  int i = t->hlen++;
  while (i > 0) {
    int p = (i - 1) / 2;
    if (t->n[t->heap[p]].gap >= t->n[k].gap) break;
    t->heap[i] = t->heap[p]; i = p;
  }
  t->heap[i] = k;
}

static int hpop(Tree *t) {
  if (!t->hlen) return -1;
  int top = t->heap[0], last = t->heap[--t->hlen], i = 0;
  for (;;) {
    int c = 2 * i + 1;
    if (c >= t->hlen) break;
    if (c + 1 < t->hlen && t->n[t->heap[c + 1]].gap > t->n[t->heap[c]].gap) c++;
    if (t->n[t->heap[c]].gap <= t->n[last].gap) break;
    t->heap[i] = t->heap[c]; i = c;
  }
  if (t->hlen) t->heap[i] = last;
  return top;
}

/* Greedy refinement until the bound is at most target; returns total or -1. */
static double refine(Tree *t, double target, int budget) {
  t->len = 0;
  t->hlen = 0;
  add_node(t, 0, 1, 0, 1, 0, 0);
  hpush(t, 0);
  double total = 1.0 * t->n[0].U, lb = t->n[0].lb;
  int leaves = 1;
  while (total > target) {
    if (leaves >= budget) return -1;
    /* the point estimates approximate the integral from below: past the target, give up */
    if (leaves >= 64 && lb > target) return -1;
    int best;
    do best = hpop(t);
    while (best >= 0 && !(t->n[best].gap > 0 && (t->n[best].ea < MAXDEPTH || t->n[best].eb < MAXDEPTH)));
    if (best < 0) return -1;
    Node x = t->n[best];
    double area = (x.b - x.a) * (x.d - x.c);
    double before = area * x.U;
    /* try both splits, keep the better one */
    int base = t->len;
    double qu = (x.a + x.b) / 2, qv = (x.c + x.d) / 2;
    double su = 1e9, sv = 1e9;
    int u1 = -1, u2 = -1, v1 = -1, v2 = -1;
    if (x.ea < MAXDEPTH) {
      u1 = add_node(t, x.a, qu, x.c, x.d, x.ea + 1, x.eb);
      u2 = add_node(t, qu, x.b, x.c, x.d, x.ea + 1, x.eb);
      su = (qu - x.a) * (x.d - x.c) * t->n[u1].U + (x.b - qu) * (x.d - x.c) * t->n[u2].U;
    }
    if (x.eb < MAXDEPTH) {
      v1 = add_node(t, x.a, x.b, x.c, qv, x.ea, x.eb + 1);
      v2 = add_node(t, x.a, x.b, qv, x.d, x.ea, x.eb + 1);
      sv = (x.b - x.a) * (qv - x.c) * t->n[v1].U + (x.b - x.a) * (x.d - qv) * t->n[v2].U;
    }
    Node *y = &t->n[best];
    int pick_u = su < sv - 1e-15 || (!(sv < su - 1e-15) && x.ea <= x.eb);
    if (pick_u) {
      y->split = 1; y->l = u1; y->r = u2; y->qe = x.ea + 1;
      y->q = (long long)llround(qu * ldexp(1, y->qe));
      if (v1 >= 0) { t->n[v1].split = -1; t->n[v2].split = -1; }
      hpush(t, u1); hpush(t, u2);
      total += su - before;
      lb += t->n[u1].lb + t->n[u2].lb - x.lb;
    } else {
      y->split = 2; y->l = v1; y->r = v2; y->qe = x.eb + 1;
      y->q = (long long)llround(qv * ldexp(1, y->qe));
      if (u1 >= 0) { t->n[u1].split = -1; t->n[u2].split = -1; }
      hpush(t, v1); hpush(t, v2);
      total += sv - before;
      lb += t->n[v1].lb + t->n[v2].lb - x.lb;
    }
    (void)base;
    leaves++;
  }
  return total;
}

static void emit(Tree *t, int k, char **buf, size_t *len, size_t *cap) {
  Node *x = &t->n[k];
  char tmp[64];
  int m;
  if (x->split == 1 || x->split == 2)
    m = snprintf(tmp, sizeof tmp, "%c %lld %d ", x->split == 1 ? 'U' : 'V', x->q, x->qe);
  else if (x->U >= 1)
    m = snprintf(tmp, sizeof tmp, "A ");
  else
    m = snprintf(tmp, sizeof tmp, "L %.0f ", x->U * GRID);
  if (*len + m + 1 > *cap) { *cap = 2 * *cap + m + 1; *buf = realloc(*buf, *cap); }
  memcpy(*buf + *len, tmp, m); *len += m; (*buf)[*len] = 0;
  if (x->split == 1 || x->split == 2) { emit(t, x->l, buf, len, cap); emit(t, x->r, buf, len, cap); }
}

static void region(Tree *t, int jlo, int jhi, int ilo, int ihi) {
  int cells = 0;
  double target = 2;
  for (int j = jlo; j <= jhi; j++)
    for (int i = ilo; i <= ihi; i++)
      if (UPPER[j][i] > 0) { cells++; if (UPPER[j][i] < target) target = UPPER[j][i]; }
  if (!cells) return;
  int budget = (int)(PER_CELL * cells);
  if (budget > MAX_BUDGET) budget = MAX_BUDGET;
  if (budget < 64) budget = 64;
  t->mu = iv(ilo / 64.0, (ihi + 1) / 64.0); t->muhi = (ihi + 1) / 64.0;
  t->al = iv(jlo / 64.0, (jhi + 1) / 64.0);
  t->eta = iv(ETALO, ETAHI);
  double total = refine(t, target - 1e-9, budget);
  if (total >= 0) {
    int leaves = 0;
    for (int k = 0; k < t->len; k++) leaves += t->n[k].split == 0;
    size_t len = 0, cap = 4096;
    char *buf = malloc(cap);
    buf[0] = 0;
    emit(t, 0, &buf, &len, &cap);
    pthread_mutex_lock(&OUT);
    printf("R %d %d %d %d %d %d %.12f %.12f : %s\n", E, jlo, jhi, ilo, ihi, leaves, total, target, buf);
    fflush(stdout);
    pthread_mutex_unlock(&OUT);
    free(buf);
    return;
  }
  if (jlo == jhi && ilo == ihi) {
    pthread_mutex_lock(&OUT);
    printf("F %d %d %d\n", E, jlo, ilo);
    fflush(stdout);
    pthread_mutex_unlock(&OUT);
    return;
  }
  if (jhi - jlo >= ihi - ilo) {
    int m = (jlo + jhi) / 2;
    region(t, jlo, m, ilo, ihi); region(t, m + 1, jhi, ilo, ihi);
  } else {
    int m = (ilo + ihi) / 2;
    region(t, jlo, jhi, ilo, m); region(t, jlo, jhi, m + 1, ihi);
  }
}

static int NEXT = 0;
static pthread_mutex_t Q = PTHREAD_MUTEX_INITIALIZER;

static void *worker(void *arg) {
  (void)arg;
  Tree t = {0};
  int tiles = N / TILE;
  for (;;) {
    pthread_mutex_lock(&Q);
    int k = NEXT++;
    pthread_mutex_unlock(&Q);
    if (k >= tiles * tiles) break;
    int tj = k / tiles, ti = k % tiles;
    region(&t, tj * TILE, tj * TILE + TILE - 1, ti * TILE, ti * TILE + TILE - 1);
  }
  free(t.n);
  free(t.heap);
  return NULL;
}

int main(int argc, char **argv) {
  int threads = argc > 1 ? atoi(argv[1]) : 1;
  if (scanf("%d %lf %lf %lf %d %d", &E, &ETALO, &ETAHI, &PER_CELL, &MAX_BUDGET, &TILE) != 6) return 2;
  int j, i;
  double u;
  while (scanf("%d %d %lf", &j, &i, &u) == 3)
    if (j > 0 && i > 0) UPPER[j][i] = u; /* the checker needs μ, α lower ends > 0 */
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
