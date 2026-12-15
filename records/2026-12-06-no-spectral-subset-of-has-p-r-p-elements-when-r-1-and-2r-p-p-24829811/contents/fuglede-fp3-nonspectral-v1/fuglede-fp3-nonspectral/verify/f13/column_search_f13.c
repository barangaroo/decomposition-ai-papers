/*
 * Second, separately written check of the line-sum statements in Lemma 10 and
 * Theorem 9 (paper, Section 4).  Written from the statements only; it shares no
 * code with verify_radon_f13.c / verify_f13.py and does not use the polynomial
 * profiles of Lemma 8.
 *
 * Method: direct search for f : F_13^2 -> {0,..,fmax} such that every line with
 * slope in U has sum exactly m and every other line has sum at most B.  The
 * vertical direction (slope "inf") is required to be in U, so each column
 * {x = c} carries mass exactly m; the search fills the columns x = 0..12 one at
 * a time with a multiset of m points (multiplicity <= fmax), keeping the running
 * sums of all 14*13 lines and pruning as soon as a bound is exceeded.  Since every
 * column carries mass, a translation in y moves some point of column 0 to (0,0);
 * we therefore require f(0,0) >= 1.  With option -F (Theorem 9), every direction
 * outside U must also have some line sum strictly between 0 and 13.
 *
 * Usage: column_search_f13 m fmax B F|- s1 s2 ... sK   (slopes 0..12, 13 = inf;
 *        13 must be among them).  Prints the number of solutions with f(0,0) >= 1
 *        and, for each solution found (up to 3, or all if PRINT_ALL is set in the
 *        environment), its weight pattern.
 * Exit status 0 on normal completion.  Integer arithmetic only.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define P 13
#define NDIR 14

static int m, fmax_, B, forbid_full;
static int inU[NDIR];
static int cnt[NDIR][P];       /* running line sums; direction 13 unused */
static int f[P][P];
static long long nsol = 0;
static long long nodes = 0;
static int print_all = 0;

/* column options: multisets of m elements of {0..12}, multiplicity <= fmax */
static int nopt = 0;
static int optmult[600][P];

static void gen_opts(int y, int left, int *cur) {
    if (y == P) {
        if (left == 0) {
            memcpy(optmult[nopt], cur, sizeof(int) * P);
            nopt++;
        }
        return;
    }
    for (int k = 0; k <= left && k <= fmax_; k++) {
        cur[y] = k;
        gen_opts(y + 1, left - k, cur);
    }
    cur[y] = 0;
}

static int line_index(int s, int x, int y) { /* line y - s x = t */
    return ((y - s * x) % P + P * P) % P;
}

static void report(void) {
    if (print_all || nsol <= 3) {
        printf("solution %lld:", nsol);
        for (int x = 0; x < P; x++)
            for (int y = 0; y < P; y++)
                if (f[x][y]) printf(" (%d,%d)x%d", x, y, f[x][y]);
        printf("\n");
    }
}

static void dfs(int x) {
    nodes++;
    if (x == P) {
        for (int s = 0; s < P; s++)
            for (int t = 0; t < P; t++) {
                if (inU[s] && cnt[s][t] != m) return;
            }
        if (forbid_full) {
            for (int s = 0; s < P; s++) {
                if (inU[s]) continue;
                int mid = 0;
                for (int t = 0; t < P; t++)
                    if (cnt[s][t] > 0 && cnt[s][t] < P) mid = 1;
                if (!mid) return;
            }
        }
        nsol++;
        report();
        return;
    }
    for (int o = 0; o < nopt; o++) {
        if (x == 0 && optmult[o][0] == 0) continue; /* f(0,0) >= 1 */
        int ok = 1;
        int s, y;
        for (y = 0; y < P && ok; y++) {
            int k = optmult[o][y];
            if (!k) continue;
            for (s = 0; s < P; s++) {
                int t = line_index(s, x, y);
                cnt[s][t] += k;
                if (cnt[s][t] > (inU[s] ? m : B)) ok = 0;
            }
            f[x][y] = k;
            if (!ok) { y++; break; }
        }
        if (ok) {
            /* lines of uniform slopes must still be completable: remaining columns
               (P-1-x of them) add at most fmax to each line */
            for (s = 0; s < P && ok; s++) {
                if (!inU[s]) continue;
                for (int t = 0; t < P; t++)
                    if (cnt[s][t] + fmax_ * (P - 1 - x) < m) { ok = 0; break; }
            }
            if (ok) dfs(x + 1);
        }
        /* undo the columns entries 0..y-1 that were added */
        for (int yy = 0; yy < y; yy++) {
            int k = optmult[o][yy];
            if (!k) continue;
            for (s = 0; s < P; s++) cnt[s][line_index(s, x, yy)] -= k;
            f[x][yy] = 0;
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s m fmax B F|- slopes...\n", argv[0]);
        return 2;
    }
    m = atoi(argv[1]);
    fmax_ = atoi(argv[2]);
    B = atoi(argv[3]);
    forbid_full = (argv[4][0] == 'F');
    print_all = (getenv("PRINT_ALL") != NULL);
    memset(inU, 0, sizeof inU);
    for (int i = 5; i < argc; i++) {
        int s = atoi(argv[i]);
        if (s < 0 || s > 13) return 2;
        inU[s] = 1;
    }
    if (!inU[13]) {
        fprintf(stderr, "slope 13 (vertical) must be in U\n");
        return 2;
    }
    int cur[P] = {0};
    gen_opts(0, m, cur);
    memset(cnt, 0, sizeof cnt);
    memset(f, 0, sizeof f);
    dfs(0);
    printf("RESULT m=%d fmax=%d B=%d F=%d U=", m, fmax_, B, forbid_full);
    for (int s = 0; s < NDIR; s++) if (inU[s]) printf("%d,", s);
    printf(" solutions=%lld nodes=%lld\n", nsol, nodes);
    return 0;
}
