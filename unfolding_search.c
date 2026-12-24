/* unfolding_search.c: complete search on Problem 1' of Kratochvil, Manuel, Miller and Proskurowski (Australas. J. Combin. 18 (1998) 277-292):
   is there a graph all of whose induced subgraphs are unfolding, but which is not strong unfolding?

   Input: connected graphs in graph6 format, one in a line, at most 10 vertices, for example from the program geng of the package nauty.
   Compile and run:   cc -O2 -o unfolding_search unfolding_search.c -lm
                      geng -cq 8 | ./unfolding_search all
                      geng -cq 9 | ./unfolding_search
                      geng -cq 6 | ./unfolding_search problem1
   For every graph the program tests
     (1) for every set W of vertices and every subset C of W: let k be the least number of elements of C in a closed neighbourhood of the graph
         induced by W. Can C be coloured with k colours such that every closed neighbourhood contains all k colours?
     (2) if (1) is true for all W and C: for every vector x in {0,...,M}^n: let k be the least weight x(N[v]) of a closed neighbourhood. Are there k
         dominating sets that together use every vertex v at most x[v] times?
   Here M = max(ceil(n/2), floor(n - sqrt(4n+1) + 1)). By Theorem 1 of Abdi and Schwarcz (arXiv 2606.16543v2) these vectors x are enough to decide
   whether a graph with n vertices is strong unfolding. Without the word "all", part (2) is left out for chordal graphs, for which (1) implies strong
   unfolding by Theorem 3.4 of the paper of 1998.
   With the word "problem1" part (1) looks only at the whole graph, W = V. This is Problem 1 of the same paper.
   A graph that passes (1) and fails (2) is printed. The last line says how many graphs passed (1), and how many of them passed (2). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned int set;
static int n;
static set nb[16];                      /* closed neighbourhoods */

/* ---- part (1): colourings ---- */
static int vert[16], nvert, col[16];
static set hood[16];                    /* closed neighbourhoods inside W */
static int nhood;

/* the vertices vert[0..i-1] have colours; can the others be coloured such that every set hood[h], cut with C, contains all k colours? */
static int colour(int k, int i, int used) {
  int h, c;
  for (h = 0; h < nhood; h++) {         /* colours that are missing in hood[h] must fit on its uncoloured vertices */
    set seen = 0; int freev = 0, j;
    for (j = 0; j < nvert; j++) if (hood[h] >> vert[j] & 1) { if (j < i) seen |= 1u << col[j]; else freev++; }
    if (k - __builtin_popcount(seen) > freev) return 0;
  }
  if (i == nvert) return 1;
  for (c = 0; c < k && c <= used; c++) { col[i] = c; if (colour(k, i + 1, c == used ? used + 1 : used)) return 1; }
  return 0;
}

static int unfolding(set W) {
  set C; int v;
  nhood = 0;
  for (v = 0; v < n; v++) if (W >> v & 1) hood[nhood++] = nb[v] & W;
  for (C = W; C; C = (C - 1) & W) {
    int k = 99, h;
    for (h = 0; h < nhood; h++) { int c = __builtin_popcount(hood[h] & C); if (c < k) k = c; }
    if (k < 2) continue;                /* nothing to show for k = 0 and k = 1 */
    nvert = 0;
    for (v = 0; v < n; v++) if (C >> v & 1) vert[nvert++] = v;
    if (!colour(k, 0, 0)) return 0;
  }
  return 1;
}

static int chordal(void) {              /* remove vertices whose closed neighbourhood is a clique */
  set left = (1u << n) - 1; int found = 1;
  while (left && found) {
    int v, u;
    found = 0;
    for (v = 0; v < n && !found; v++) if (left >> v & 1) {
      set N = nb[v] & left; int ok = 1;
      for (u = 0; u < n && ok; u++) if (N >> u & 1 && (N & ~nb[u])) ok = 0;
      if (ok) { left &= ~(1u << v); found = 1; }
    }
  }
  return !left;
}

/* ---- part (2): packings of dominating sets in multisets ---- */
static signed char *best; static long cap;
static int strong(int M) {
  static set dom[1024]; static long shift[1024];
  long pw[17], total, code; int v, i, nd = 0, x[17]; set all = (1u << n) - 1, D;
  for (D = 1; D <= all; D++) {          /* the minimal dominating sets */
    int ok = 1;
    for (v = 0; v < n && ok; v++) if (!(nb[v] & D)) ok = 0;
    for (i = 0; i < n && ok; i++) if (D >> i & 1) {
      set E = D & ~(1u << i); int o = 1;
      for (v = 0; v < n && o; v++) if (!(nb[v] & E)) o = 0;
      if (o) ok = 0;
    }
    if (ok) dom[nd++] = D;
  }
  pw[0] = 1; for (v = 0; v < n; v++) pw[v + 1] = pw[v] * (M + 1);
  total = pw[n];
  if (total > cap) { best = realloc(best, total); cap = total; }
  for (i = 0; i < nd; i++) { shift[i] = 0; for (v = 0; v < n; v++) if (dom[i] >> v & 1) shift[i] += pw[v]; }
  best[0] = 0; memset(x, 0, sizeof x);
  for (code = 1; code < total; code++) {
    int first = 0, k = 1 << 20, b; set supp = 0;
    for (v = 0; ++x[v] > M; v++) x[v] = 0;         /* the digits of code in base M + 1 */
    while (!x[first]) first++;
    for (v = first; v < n; v++) if (x[v]) supp |= 1u << v;
    b = best[code - pw[first]];         /* one copy of the vertex "first" is not used ... */
    for (i = 0; i < nd; i++)            /* ... or it lies in a dominating set of the packing */
      if (dom[i] >> first & 1 && !(dom[i] & ~supp)) { int t = 1 + best[code - shift[i]]; if (t > b) b = t; }
    best[code] = (signed char)b;
    for (v = 0; v < n; v++) { int s = 0; set N; for (N = nb[v]; N; N &= N - 1) s += x[__builtin_ctz(N)]; if (s < k) k = s; }
    if (b < k) { printf("  fails for k = %d, multiset", k); for (v = 0; v < n; v++) printf(" %d", x[v]); printf("\n"); return 0; }
  }
  return 1;
}

int main(int argc, char **argv) {
  char line[64]; long graphs = 0, hered = 0, good = 0, skipped = 0; int M = 0;
  int whole = argc > 1 && !strcmp(argv[1], "problem1"), everything = whole || (argc > 1 && !strcmp(argv[1], "all"));
  while (scanf("%63s", line) == 1) {
    int i, j, bit = 0, ok = 1, size, a, b; set W, all;
    n = line[0] - 63; if (n < 1 || n > 10) { printf("only graphs with 1 to 10 vertices\n"); return 1; }
    a = (n + 1) / 2; b = (int)floor(n - sqrt(4.0 * n + 1) + 1); M = a > b ? a : b;
    for (i = 0; i < n; i++) nb[i] = 1u << i;
    for (j = 1; j < n; j++) for (i = 0; i < j; i++, bit++) if ((line[1 + bit / 6] - 63) >> (5 - bit % 6) & 1) { nb[i] |= 1u << j; nb[j] |= 1u << i; }
    graphs++; all = (1u << n) - 1;
    for (size = whole ? n : 4; size <= n && ok; size++)   /* small induced subgraphs first; with at most 3 vertices all are unfolding */
      for (W = 1; W <= all && ok; W++) if (__builtin_popcount(W) == size && !unfolding(W)) ok = 0;
    if (!ok) continue;
    hered++;
    if (!everything && chordal()) { skipped++; continue; }
    if (strong(M)) good++; else printf("COUNTEREXAMPLE %s\n", line);
  }
  printf("graphs %ld; passed (1): %ld; chordal and not tested further: %ld; strong unfolding (multiplicities up to %d): %ld\n",
         graphs, hered, skipped, M, good);
  return hered != good + skipped;
}
