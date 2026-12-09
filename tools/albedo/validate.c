/* Print the native interval upper of every bounded leaf of a cell seed, one per line, in the
 * order scripts/certify-albedo-rocq.py lists them (for comparison with the cached Rocq
 * bounds). Usage: validate SEED mulo muhi allo alhi etalo etahi floor */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ival.h"

static FILE *in;
static Iv MU, AL, ETA;
static double FLOOR, MUHI;

static void walk(double a, double b, double c, double d) {
  char t[16];
  if (fscanf(in, "%15s", t) != 1) { fprintf(stderr, "truncated\n"); exit(1); }
  if (!strcmp(t, "A")) return;
  if (!strcmp(t, "L")) {
    int iso = MUHI <= 1 && d < 1;
    printf("%.17g\n", leaf_upper(iso, MU, AL, ETA, FLOOR, a, b, c, d));
    return;
  }
  long long n, den;
  if (fscanf(in, "%lld %lld", &n, &den) != 2) exit(1);
  double q = (double)n / (double)den;
  if (!strcmp(t, "U")) { walk(a, q, c, d); walk(q, b, c, d); }
  else { walk(a, b, c, q); walk(a, b, q, d); }
}

int main(int argc, char **argv) {
  if (argc != 9) return 2;
  in = fopen(argv[1], "r");
  char hdr[16];
  if (!in || fscanf(in, "%15s", hdr) != 1) return 1;
  MU = iv(atof(argv[2]), atof(argv[3])); MUHI = atof(argv[3]);
  AL = iv(atof(argv[4]), atof(argv[5]));
  ETA = iv(atof(argv[6]), atof(argv[7]));
  FLOOR = dn(atof(argv[8]));
  walk(0, 1, 0, 1);
  return 0;
}
