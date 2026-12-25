/* Independent check, written from the text of the paper only.

   Build and run:  cc -O2 -o independent independent.c && ./independent

   1. The construction, with conditions (2) and (4) and the progress count
      tested after each step, on
        - all weak orders on all acceptability graphs for n = 2, 3, 4,
        - all strict complete lists for n = 5 (list of person 0 fixed,
          which loses nothing up to relabelling),
        - random lists with ties and omissions for n = 5, ..., 10.
      Each output is compared with an exact best alternative matching.
   2. The exact optimum b(I), without the construction, for all strict
      complete lists with n = 5.
   3. The lower-bound examples for n = 3, ..., 9 over every matching. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 10

static int n;
static int score[MAXN][MAXN];              /* > 0 acceptable, larger is better */
static int list[MAXN][MAXN], pos[MAXN][MAXN]; /* strict complete lists         */
static int centre[MAXN], leaves[MAXN], leaf[MAXN][2], at[MAXN], first[MAXN];
static int setaside, retired;

static uint64_t state = 88172645463325252ull;
static int rnd(int k) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return (int)((state >> 32) % (uint64_t)k);
}
static void need(int ok, const char *what) {
    if (!ok) { printf("FAILED: %s, n = %d\n", what, n); exit(1); }
}

/* ---- exact best alternative by recursion over subsets ---- */
static int best_alternative(const int *mate) {
    static int best[1 << MAXN];
    int w[MAXN][MAXN];
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            w[i][j] = (i == j || score[i][j] <= 0 || score[j][i] <= 0) ? 0
                : (score[i][j] > score[i][mate[i]]) + (score[j][i] > score[j][mate[j]]);
    best[0] = 0;
    for (int s = 1; s < 1 << n; s++) {
        int i = 0;
        while (s >> (i + 1)) i++;
        int rest = s ^ (1 << i), value = best[rest];
        for (int j = 0; j < i; j++)
            if (rest >> j & 1 && best[rest ^ (1 << j)] + w[i][j] > value)
                value = best[rest ^ (1 << j)] + w[i][j];
        best[s] = value;
    }
    return best[(1 << n) - 1];
}

/* ---- all partial matchings; mate[i] = i means single ---- */
static int all[10000][MAXN], count_all, cur[MAXN];
static void enumerate(int used) {
    int i = 0;
    while (i < n && used >> i & 1) i++;
    if (i == n) { memcpy(all[count_all++], cur, sizeof cur); return; }
    cur[i] = i;
    enumerate(used | 1 << i);
    for (int j = i + 1; j < n; j++)
        if (!(used >> j & 1)) {
            cur[i] = j; cur[j] = i;
            enumerate(used | 1 << i | 1 << j);
        }
}
static int optimum(void) {                 /* complete lists only */
    int value = n;
    for (int k = 0; k < count_all; k++) {
        int v = best_alternative(all[k]);
        if (v < value) value = v;
    }
    return value;
}

/* ---- the construction ---- */
static void attach(int x, int c) { need(leaves[c] < 2, "star size"); leaf[c][leaves[c]++] = x; at[x] = c; }
static void detach(int x) {
    int c = at[x];
    if (leaf[c][0] == x) leaf[c][0] = leaf[c][1];
    leaves[c]--; at[x] = -1;
}
static int worst(int c) {
    return leaves[c] == 2 && pos[c][leaf[c][1]] > pos[c][leaf[c][0]] ? leaf[c][1] : leaf[c][0];
}
static int limit(int x) { return at[x] >= 0 ? pos[x][at[x]] : pos[x][first[x]]; }
static int refuses(int c, int x) { return leaves[c] == 0 || pos[c][worst(c)] < pos[c][x]; }

static void test2(void) {
    for (int a = 0; a < n; a++) {
        need(centre[a] ? leaves[a] >= 1 && at[a] < 0 : leaves[a] == 0, "roles");
        if (at[a] < 0) continue;
        for (int k = 0; k < pos[a][at[a]]; k++)
            need(centre[list[a][k]] && refuses(list[a][k], a), "condition (2)");
    }
}
static void test4(void) {
    for (int x = 0; x < n; x++)
        if (!centre[x] && x != setaside && x != retired)
            for (int k = 0; k < limit(x); k++)
                need(!centre[list[x][k]] || refuses(list[x][k], x), "condition (4)");
}
static void prepare(void) {
    for (int x = 0; x < n; x++) {
        if (centre[x] || at[x] >= 0) continue;
        for (int k = 0; k < limit(x); k++) {
            int c = list[x][k];
            if (refuses(c, x)) continue;
            if (leaves[c] == 2) detach(worst(c));
            attach(x, c);
            test2();
            x = -1;                        /* start again */
            break;
        }
    }
}
static void repair(int hole) {
    for (;;) {
        int a = -1;
        for (int k = 0; k < n - 1 && a < 0; k++) {
            int x = list[hole][k];
            if (!centre[x] && x != setaside && pos[x][hole] < limit(x)) a = x;
        }
        if (a < 0) { centre[hole] = 0; retired = hole; test4(); return; }
        int old = at[a];
        if (old >= 0) detach(a);
        attach(a, hole);
        test4();
        if (old < 0 || leaves[old] == 1) return;
        hole = old;
    }
}
static int covered(int *r) {
    int c = 0, h = 0;
    for (int i = 0; i < n; i++) { c += centre[i]; h += leaves[i]; }
    *r = c;
    return c + h;
}
static void construct(int *mate) {
    int r, before;
    for (int i = 0; i < n; i++) { centre[i] = leaves[i] = 0; at[i] = -1; mate[i] = i; }
    while (before = covered(&r), 3 * r < n) {
        setaside = retired = -1;
        for (int x = 0; x < n; x++)
            for (int k = n - 2; k >= 0; k--)
                if (!centre[list[x][k]]) first[x] = list[x][k];
        prepare();
        test4();
        int done = 0, p = -1, q = -1;
        for (int x = 0; x < n && !done; x++)
            if (!centre[x] && at[x] < 0) {
                int y = first[x];
                if (at[y] >= 0 && leaves[at[y]] == 1) continue;
                if (at[y] >= 0) detach(y);
                centre[y] = 1; attach(x, y); done = 1;
            }
        if (!done) {
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++)
                    if (!centre[i] && !centre[j] && at[i] < 0 && at[j] < 0 && first[i] == first[j]) { p = i; q = j; }
            need(p >= 0, "two free people with one favourite");
            int y = setaside = first[p], hole = at[y];
            detach(y);
            repair(hole);
            centre[y] = 1;
            if (at[p] < 0) attach(p, y);
            if (at[q] < 0) attach(q, y);
        }
        test2();
        need(covered(&r) > before, "progress");
    }
    for (int c = 0; c < n; c++)
        if (centre[c]) {
            int a = leaf[c][0];
            if (leaves[c] == 2 && worst(c) == a) a = leaf[c][1];
            mate[c] = a; mate[a] = c;
        }
}

/* Break ties at random, append unacceptable partners, construct, project. */
static int solve(void) {
    int mate[MAXN];
    for (int i = 0; i < n; i++) {
        int k = 0;
        score[i][i] = 0;
        for (int j = 0; j < n; j++) if (j != i) list[i][k++] = j;
        for (int a = k - 1; a > 0; a--) {
            int b = rnd(a + 1), t = list[i][a];
            list[i][a] = list[i][b]; list[i][b] = t;
        }
        for (int a = 1; a < k; a++)
            for (int b = a; b > 0 && score[i][list[i][b]] > score[i][list[i][b - 1]]; b--) {
                int t = list[i][b]; list[i][b] = list[i][b - 1]; list[i][b - 1] = t;
            }
        for (int a = 0; a < k; a++) pos[i][list[i][a]] = a;
    }
    construct(mate);
    for (int i = 0; i < n; i++)
        if (mate[i] != i && score[i][mate[i]] <= 0) { mate[mate[i]] = mate[i]; mate[i] = i; }
    int v = best_alternative(mate);
    need(v <= 2 * n / 3, "bound floor(2n/3)");
    return v;
}

static int orders[2000][MAXN], norders;
static void weak_orders(int k, int *v) {   /* -1 unacceptable, else levels 1, 2, ... */
    if (k == n - 1) {
        int seen = 0;
        for (int i = 0; i < k; i++) if (v[i] > 0) seen |= 1 << (v[i] - 1);
        if (!(seen & (seen + 1))) memcpy(orders[norders++], v, (size_t)(n - 1) * sizeof(int));
        return;
    }
    for (v[k] = -1; v[k] < n; v[k]++) if (v[k]) weak_orders(k + 1, v);
}
static void set_list(int i, const int *v) {
    score[i][i] = 0;
    for (int k = 0; k < n - 1; k++) score[i][k >= i ? k + 1 : k] = v[k];
}

int main(void) {
    int v[MAXN], d[MAXN];
    for (n = 2; n <= 4; n++) {
        long total = 0; int top = 0;
        norders = 0; weak_orders(0, v); memset(d, 0, sizeof d);
        for (;;) {
            int ok = 1, i;
            for (i = 0; i < n; i++) set_list(i, orders[d[i]]);
            for (i = 0; i < n; i++)
                for (int j = 0; j < i; j++) ok &= (score[i][j] > 0) == (score[j][i] > 0);
            if (ok) { int g = solve(); total++; if (g > top) top = g; }
            for (i = n - 1; i >= 0 && ++d[i] == norders; i--) d[i] = 0;
            if (i < 0) break;
        }
        printf("n=%d, all weak orders on all graphs: %ld inputs, largest gain %d\n", n, total, top);
    }
    n = 5;
    {
        long total = 0; int top = 0, opt = 0, strict = 0;
        norders = 0; weak_orders(0, v);
        for (int k = 0; k < norders; k++) {
            int seen = 0;
            for (int i = 0; i < 4; i++) if (orders[k][i] > 0) seen |= 1 << orders[k][i];
            if (seen == 30) memmove(orders[strict++], orders[k], sizeof orders[0]);
        }
        need(strict == 24, "number of strict lists");
        count_all = 0; enumerate(0); memset(d, 0, sizeof d);
        for (;;) {
            int i, g;
            for (i = 0; i < n; i++) set_list(i, orders[d[i]]);
            g = solve(); total++; if (g > top) top = g;
            g = optimum(); if (g > opt) opt = g;
            for (i = n - 1; i > 0 && ++d[i] == strict; i--) d[i] = 0;
            if (i == 0) break;
        }
        printf("n=5, all strict complete lists: %ld inputs, largest gain %d, largest optimum b(I) %d\n", total, top, opt);
    }
    for (n = 5; n <= 10; n++) {
        int runs = n < 9 ? 40000 : 5000, top = 0;
        for (int t = 0; t < runs; t++) {
            int levels = 1 + rnd(n + 3), dense = 1 + rnd(4), shape = rnd(3);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    score[i][j] = 1 + rnd(levels) + (shape == 1 ? n - j : shape == 2 ? (j - i + n) % n / 2 : 0);
            for (int i = 0; i < n; i++)
                for (int j = 0; j < i; j++) if (rnd(4) >= dense) score[i][j] = score[j][i] = -1;
            int g = solve(); if (g > top) top = g;
        }
        printf("n=%d, random lists with ties and omissions: %d inputs, largest gain %d\n", n, runs, top);
    }
    for (n = 3; n <= 9; n++) {
        int runs = n < 8 ? 200 : 5;
        count_all = 0; enumerate(0);
        for (int t = 0; t < runs; t++) {
            int done = 0;
            for (int i = 0; i < n; i++) {   /* random strict tail */
                for (int j = 0; j < n; j++) score[i][j] = j + 1;
                for (int j = n - 1; j > 0; j--) {
                    int b = rnd(j + 1), s = score[i][j];
                    score[i][j] = score[i][b]; score[i][b] = s;
                }
            }
            for (int len = n % 3 == 2 ? 5 : 3; done + len <= n; done += len, len = 3)
                for (int k = 0; k < len; k++) {
                    score[done + k][done + (k + 1) % len] = n + 2;
                    score[done + k][done + (k + len - 1) % len] = n + 1;
                }
            for (int i = 0; i < n; i++) score[i][i] = 0;
            need(optimum() == 2 * n / 3, "lower bound");
        }
        printf("n=%d, cycle example: optimum over all %d matchings is %d (%d tails)\n", n, count_all, 2 * n / 3, runs);
    }
    puts("All independent checks passed.");
    return 0;
}
