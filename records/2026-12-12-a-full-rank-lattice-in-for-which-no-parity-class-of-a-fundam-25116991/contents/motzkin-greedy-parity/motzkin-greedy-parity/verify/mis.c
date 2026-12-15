// Exact maximum independent set for small graphs (n <= 256), bitset branch and bound.
// Build: cc -O3 -shared -fPIC -o libmis.dylib mis.c   (or .so)
// Used through ctypes by motzkin2d.py.  Exploration tool: results used in proofs are re-checked independently.
#include <stdint.h>
#include <string.h>

#define W 4
typedef struct { uint64_t w[W]; } bs;

static int n;
static bs adj[256];
static int best, target;
static bs bestset;
static long long nodes, node_limit;
static int aborted;

static inline int pc(const bs *a) {
    int c = 0;
    for (int i = 0; i < W; i++) c += __builtin_popcountll(a->w[i]);
    return c;
}
static inline int pc_and(const bs *a, const bs *b) {
    int c = 0;
    for (int i = 0; i < W; i++) c += __builtin_popcountll(a->w[i] & b->w[i]);
    return c;
}
static inline void clr(bs *a, int v) { a->w[v >> 6] &= ~(1ULL << (v & 63)); }
static inline void set(bs *a, int v) { a->w[v >> 6] |= (1ULL << (v & 63)); }
static inline int tst(const bs *a, int v) { return (a->w[v >> 6] >> (v & 63)) & 1; }
static inline void andnot(bs *a, const bs *b) { for (int i = 0; i < W; i++) a->w[i] &= ~b->w[i]; }
static inline int first(const bs *a) {
    for (int i = 0; i < W; i++) if (a->w[i]) return (i << 6) + __builtin_ctzll(a->w[i]);
    return -1;
}

static void rec(bs P, bs S, int size) {
    if (aborted) return;
    if (++nodes > node_limit && node_limit > 0) { aborted = 1; return; }
    for (;;) {
        int cnt = pc(&P);
        if (size + cnt <= best) return;
        if (cnt == 0) { best = size; bestset = S; return; }
        int maxd = -1, maxv = -1, reduced = 0;
        bs Q = P;
        for (int i = 0; i < W && !reduced; i++) {
            uint64_t x = Q.w[i];
            while (x) {
                int v = (i << 6) + __builtin_ctzll(x);
                x &= x - 1;
                int d = pc_and(&adj[v], &P);
                if (d <= 1) { // take v
                    set(&S, v); size++;
                    clr(&P, v); andnot(&P, &adj[v]);
                    reduced = 1; break;
                }
                if (d > maxd) { maxd = d; maxv = v; }
            }
        }
        if (reduced) continue;
        if (maxd == 2) { // disjoint cycles
            bs R = P;
            while (1) {
                int v = first(&R);
                if (v < 0) break;
                // walk the cycle
                int len = 0, prev = -1, cur = v;
                int take = 1;
                do {
                    clr(&R, cur);
                    if (take) { set(&S, cur); }
                    len++;
                    bs nb; for (int i = 0; i < W; i++) nb.w[i] = adj[cur].w[i] & P.w[i];
                    if (prev >= 0) clr(&nb, prev);
                    int a = first(&nb);
                    // of the two neighbours, go to the one not equal prev; at start pick either
                    prev = cur; cur = a; take = !take;
                } while (cur != v && cur >= 0 && tst(&R, cur));
                // len vertices on cycle; we took ceil(len/2) alternating starting at v; if len odd, drop the last taken
                if (len & 1) { clr(&S, prev); size += len / 2; }
                else size += len / 2;
            }
            if (size > best) { best = size; bestset = S; }
            return;
        }
        // bound: cnt - greedy matching
        {
            bs R = P; int m = 0;
            for (;;) {
                int v = first(&R);
                if (v < 0) break;
                clr(&R, v);
                bs nb; for (int i = 0; i < W; i++) nb.w[i] = adj[v].w[i] & R.w[i];
                int u = first(&nb);
                if (u >= 0) { clr(&R, u); m++; }
            }
            if (size + cnt - m <= best) return;
        }
        // branch on maxv
        {
            bs P1 = P, S1 = S;
            clr(&P1, maxv); andnot(&P1, &adj[maxv]); set(&S1, maxv);
            rec(P1, S1, size + 1);
            if (best >= target || aborted) return;
            clr(&P, maxv);
            // continue loop with v excluded
        }
    }
}

// adjw: n*W words. fix0: if nonzero, force vertex 0 into the set (valid for vertex-transitive graphs).
// target: stop as soon as an independent set of this size is found (use n for none).
// lower: only look for sets strictly larger than this (prunes); returns best found (>= lower+1) or lower if none.
// out: n bytes, membership of the best set found (only meaningful if return > lower).
long long mis_nodes(void) { return nodes; }
int mis_aborted(void) { return aborted; }

int mis(int nn, const uint64_t *adjw, int fix0, int tgt, int lower, long long limit, unsigned char *out) {
    n = nn; target = tgt; best = lower; nodes = 0; node_limit = limit; aborted = 0;
    memset(&bestset, 0, sizeof(bestset));
    for (int v = 0; v < n; v++) for (int i = 0; i < W; i++) adj[v].w[i] = adjw[v * W + i];
    bs P, S; memset(&P, 0, sizeof(P)); memset(&S, 0, sizeof(S));
    for (int v = 0; v < n; v++) set(&P, v);
    if (fix0) {
        set(&S, 0); clr(&P, 0); andnot(&P, &adj[0]);
        rec(P, S, 1);
    } else rec(P, S, 0);
    if (out) for (int v = 0; v < n; v++) out[v] = (unsigned char)tst(&bestset, v);
    return best;
}
