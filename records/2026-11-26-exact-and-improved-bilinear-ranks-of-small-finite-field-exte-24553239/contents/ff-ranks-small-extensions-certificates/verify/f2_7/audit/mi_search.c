// Independent auditor enumeration (written from scratch, no code shared with the campaign).
// Input file: n k d, then k generator rows of C1 as decimal integers (bit j = coordinate j).
// Enumerates ALL k-dim binary codes C2 of length n with min distance >= d that are
// mutually intersecting (MI) with C1 (no nonzero u in C1, v in C2 with disjoint supports).
// Exhaustive because: if u0 in C1 has weight k, supp(u0) must be an information set of C2
// (a nonzero v in C2 vanishing on supp(u0) would be disjoint from u0), so C2 has a unique
// generator matrix that is the identity on supp(u0).
// Then counts all MI pairs (C2,C3) within that partner set (=> pairwise-MI triples (C1,C2,C3)),
// and for each such triple checks the division condition det(G1 diag(w) G2^T) != 0 for all w in C3\0.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int n, k, d;
static uint32_t g1[16];
static uint8_t *bad;
static int P[32], F[32], nf;
static uint32_t *codes; // each code: k generator rows
static size_t ncodes = 0, capcodes = 0;
static long long nodes = 0;

static uint32_t expandF(uint32_t b) {
    uint32_t r = 0;
    for (int i = 0; i < nf; i++) if (b >> i & 1) r |= 1u << F[i];
    return r;
}

// Forward-checking DFS. rows[p] = chosen row for pivot position P[p] (0 if unassigned).
// lists[p] / lens[p] = candidate rows for unassigned positions, each already consistent with
// the current span (r ^ s not bad for every s in span). Since every candidate code has a unique
// generator matrix that is the identity on P, assigning positions in any order enumerates each
// code exactly once.
static void dfs(int depth, uint32_t *rows, uint32_t *span, int spanlen, uint32_t **lists, int *lens) {
    nodes++;
    if (depth == k) {
        if (ncodes == capcodes) { capcodes = capcodes ? 2 * capcodes : 1024; codes = realloc(codes, capcodes * k * sizeof(uint32_t)); }
        memcpy(codes + ncodes * k, rows, k * sizeof(uint32_t));
        ncodes++;
        return;
    }
    int best = -1;
    for (int p = 0; p < k; p++) if (!rows[p] && (best < 0 || lens[p] < lens[best])) best = p;
    if (lens[best] == 0) return;
    uint32_t *nspan = malloc(sizeof(uint32_t) * spanlen * 2);
    uint32_t *nlists[16]; int nlens[16];
    for (int p = 0; p < k; p++) nlists[p] = (!rows[p] && p != best) ? malloc(sizeof(uint32_t) * (lens[p] + 1)) : NULL;
    for (int c = 0; c < lens[best]; c++) {
        uint32_t r = lists[best][c];
        int dead = 0;
        for (int p = 0; p < k && !dead; p++) {
            nlens[p] = 0;
            if (!nlists[p]) continue;
            for (int t = 0; t < lens[p]; t++) {
                uint32_t x = lists[p][t] ^ r; int ok = 1;
                for (int s = 0; s < spanlen; s++) if (bad[x ^ span[s]]) { ok = 0; break; }
                if (ok) nlists[p][nlens[p]++] = lists[p][t];
            }
            if (nlens[p] == 0) dead = 1;
        }
        if (dead) continue;
        for (int s = 0; s < spanlen; s++) { nspan[s] = span[s]; nspan[s + spanlen] = span[s] ^ r; }
        rows[best] = r;
        dfs(depth + 1, rows, nspan, spanlen * 2, nlists, nlens);
        rows[best] = 0;
    }
    for (int p = 0; p < k; p++) free(nlists[p]);
    free(nspan);
}

static void words(const uint32_t *g, uint32_t *out) {
    for (uint32_t m = 0; m < (1u << k); m++) { uint32_t w = 0; for (int i = 0; i < k; i++) if (m >> i & 1) w ^= g[i]; out[m] = w; }
}

static int rank_mat(uint32_t *M, int r) { // rows as bitmasks of width k
    int rk = 0;
    for (int c = 0; c < k && rk < r; c++) {
        int p = -1;
        for (int i = rk; i < r; i++) if (M[i] >> c & 1) { p = i; break; }
        if (p < 0) continue;
        uint32_t t = M[p]; M[p] = M[rk]; M[rk] = t;
        for (int i = 0; i < r; i++) if (i != rk && (M[i] >> c & 1)) M[i] ^= M[rk];
        rk++;
    }
    return rk;
}

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r");
    if (!f || fscanf(f, "%d %d %d", &n, &k, &d) != 3) { fprintf(stderr, "bad input\n"); return 1; }
    for (int i = 0; i < k; i++) if (fscanf(f, "%u", &g1[i]) != 1) return 1;
    fclose(f);
    uint32_t N = 1u << n, mask = N - 1;
    uint32_t *w1 = malloc(sizeof(uint32_t) << k);
    words(g1, w1);
    for (uint32_t m = 1; m < (1u << k); m++) if (w1[m] == 0) { fprintf(stderr, "C1 not of dim k\n"); return 1; }
    int mind = 99, u0 = -1;
    for (uint32_t m = 1; m < (1u << k); m++) { int wt = __builtin_popcount(w1[m]); if (wt < mind) mind = wt; if (wt == k && u0 < 0) u0 = m; }
    printf("C1: n=%d k=%d d(C1)=%d\n", n, k, mind);
    if (mind < d) { printf("C1 has distance < d\n"); }
    if (u0 < 0) { printf("no weight-k word in C1; method not applicable\n"); return 2; }
    bad = calloc(N, 1);
    for (uint32_t v = 1; v < N; v++) if (__builtin_popcount(v) < d) bad[v] = 1;
    for (uint32_t m = 1; m < (1u << k); m++) {
        uint32_t comp = ~w1[m] & mask;
        for (uint32_t s = comp; s; s = (s - 1) & comp) bad[s] = 1;
    }
    int np = 0; nf = 0;
    for (int j = 0; j < n; j++) { if (w1[u0] >> j & 1) P[np++] = j; else F[nf++] = j; }
    uint32_t rows[16] = {0}, span0[1] = {0};
    uint32_t *lists[16]; int lens[16];
    for (int p = 0; p < k; p++) {
        lists[p] = malloc(sizeof(uint32_t) << nf); lens[p] = 0;
        for (uint32_t b = 0; b < (1u << nf); b++) { uint32_t r = (1u << P[p]) | expandF(b); if (!bad[r]) lists[p][lens[p]++] = r; }
    }
    dfs(0, rows, span0, 1, lists, lens);
    printf("search nodes=%lld  MI partner codes C2 (dim %d, d>=%d): %zu\n", nodes, k, d, ncodes);
    // weight distributions of partners (summary by enumerator)
    uint32_t *wa = malloc(sizeof(uint32_t) << k), *wb = malloc(sizeof(uint32_t) << k);
    // is C1 itself a partner?
    {
        int self = 1;
        for (uint32_t m = 1; m < (1u << k) && self; m++) for (uint32_t m2 = 1; m2 < (1u << k); m2++) if (!(w1[m] & w1[m2])) { self = 0; break; }
        printf("C1 self-MI: %d\n", self);
    }
    // distinct weight enumerators among partners
    {
        int nenum = 0; int enums[64][33]; int cnt[64];
        for (size_t c = 0; c < ncodes; c++) {
            words(codes + c * k, wa);
            int e[33] = {0};
            for (uint32_t m = 0; m < (1u << k); m++) e[__builtin_popcount(wa[m])]++;
            int found = -1;
            for (int t = 0; t < nenum; t++) if (!memcmp(enums[t], e, sizeof e)) { found = t; break; }
            if (found < 0 && nenum < 64) { memcpy(enums[nenum], e, sizeof e); cnt[nenum] = 1; nenum++; } else if (found >= 0) cnt[found]++;
        }
        for (int t = 0; t < nenum; t++) {
            printf("  enumerator #%d (%d codes):", t, cnt[t]);
            for (int j = 0; j <= n; j++) if (enums[t][j]) printf(" A%d=%d", j, enums[t][j]);
            printf("\n");
        }
    }
    // pairwise MI among partners => triples
    long long mipairs = 0, divtriples = 0;
    uint8_t *badc = malloc(N);
    for (size_t a = 0; a < ncodes; a++) {
        words(codes + a * k, wa);
        memset(badc, 0, N);
        for (uint32_t m = 1; m < (1u << k); m++) { uint32_t comp = ~wa[m] & mask; for (uint32_t s = comp; s; s = (s - 1) & comp) badc[s] = 1; }
        for (size_t b = 0; b < ncodes; b++) {
            words(codes + b * k, wb);
            int ok = 1;
            for (uint32_t m = 1; m < (1u << k); m++) if (badc[wb[m]]) { ok = 0; break; }
            if (!ok) continue;
            mipairs++;
            // division check: G1 = g1, G2 = code a, C3 = code b
            const uint32_t *g2 = codes + a * k;
            int div = 1;
            for (uint32_t m = 1; m < (1u << k) && div; m++) {
                uint32_t M[16];
                for (int i = 0; i < k; i++) { M[i] = 0; for (int j = 0; j < k; j++) if (__builtin_popcount(g1[i] & g2[j] & wb[m]) & 1) M[i] |= 1u << j; }
                if (rank_mat(M, k) < k) div = 0;
            }
            divtriples += div;
        }
    }
    printf("ordered MI pairs (C2,C3) within partner set => pairwise-MI triples with C1: %lld\n", mipairs);
    printf("of which satisfy division condition (C3\\0 subset of I(G1,G2)): %lld\n", divtriples);
    return 0;
}
