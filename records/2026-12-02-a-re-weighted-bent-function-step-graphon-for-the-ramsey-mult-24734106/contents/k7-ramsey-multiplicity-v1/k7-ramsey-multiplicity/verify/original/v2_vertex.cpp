// Exact verifier V2 (vertex decomposition, no symmetry) for the monochromatic K_7
// homomorphism density of a Cayley XOR step graphon on F_2^n.
//
// Input (text): n D  then N=2^n integers A[0..N-1] in [0,D].  Red density q(z)=A[z]/D,
// blue density 1-q(z) = (D-A[z])/D.
// For each colour with integer weights a[], computes the exact polynomial tally of
//   S = sum_{(x2..x7) in V^6} prod_{i=2..7} a(x_i) prod_{2<=i<j<=7} a(x_i ^ x_j)
// (x1 = 0 by translation; T = N*S; density t = S / (N^6 D^21)) by enumerating
// non-decreasing 6-tuples with multinomial 720/prod(m!), and recording, for every tuple,
// how many of its 21 factors take each non-D value.  Output: per colour, the list of
// distinct non-D, nonzero values, then lines "e_1 .. e_m count" (count is exact, 128-bit).
// Python (v2_eval.py) turns this into the exact rational.  No floating point anywhere.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <map>
#include <thread>
#include <algorithm>
#include <string>

typedef unsigned __int128 u128;
typedef uint64_t u64;

struct H128 { size_t operator()(const u128& k) const { u64 a = (u64)k, b = (u64)(k >> 64); return std::hash<u64>()(a * 0x9E3779B97F4A7C15ULL ^ (b + 0x7F4A7C159E3779B9ULL)); } };
typedef std::unordered_map<u128, u128, H128> Tally;

static int n, N, W;
static const int BITS = 6;  // 6 bits per class exponent (exponent <= 21)

struct Colour {
    std::vector<u64> a;             // weights
    u64 D;
    std::vector<u64> vals;          // distinct values not in {0, D}
    std::vector<u128> code;         // code[z]
    std::vector<u64> adj, full;     // N*W bitsets
};

static void build(Colour& c) {
    std::map<u64, int> idx;
    for (int z = 0; z < N; ++z) if (c.a[z] != 0 && c.a[z] != c.D) idx[c.a[z]] = 0;
    int m = 0; for (auto& kv : idx) { kv.second = m++; c.vals.push_back(kv.first); }
    if (m * BITS > 128) { fprintf(stderr, "too many classes %d\n", m); exit(2); }
    c.code.assign(N, 0);
    for (int z = 0; z < N; ++z) if (c.a[z] != 0 && c.a[z] != c.D) c.code[z] = ((u128)1) << (BITS * idx[c.a[z]]);
    c.adj.assign((size_t)N * W, 0); c.full.assign((size_t)N * W, 0);
    for (int s = 0; s < N; ++s) for (int t = 0; t < N; ++t) {
        u64 v = c.a[s ^ t];
        if (v) c.adj[(size_t)s * W + (t >> 6)] |= 1ULL << (t & 63);
        if (v == c.D) c.full[(size_t)s * W + (t >> 6)] |= 1ULL << (t & 63);
    }
}

static const u64 FACT[8] = {1, 1, 2, 6, 24, 120, 720, 5040};

struct Worker {
    const Colour* c; Tally tally; u128 lastKey = 0; u128 pend = 0; bool has = false;
    void add(u128 key, u128 cnt) {
        if (has && key == lastKey) { pend += cnt; return; }
        if (has) tally[lastKey] += pend;
        lastKey = key; pend = cnt; has = true;
    }
    void flush() { if (has) tally[lastKey] += pend; has = false; }

    // generic level: x[k] chosen for k < depth; cand = candidates (>= last), fl = full-mask
    void run(int x2lo, int x2hi, int stride0) {
        const Colour& C = *c;
        const u64* A0 = &C.adj[0];
        const u64* F0 = &C.full[0];
        std::vector<u64> cand(6 * W), fl(6 * W);
        int x[8];
        // level 2 candidates = adj[0]
        for (int x2 = x2lo; x2 < x2hi; x2 += stride0) {
            if (!((A0[x2 >> 6] >> (x2 & 63)) & 1)) continue;
            x[2] = x2;
            u128 p2 = C.code[x2];
            // C2 = adj0 & adj[x2] & (>= x2); FL2 = full0 & full[x2]
            u64* c2 = &cand[0]; u64* f2 = &fl[0];
            const u64* a2 = &C.adj[(size_t)x2 * W]; const u64* g2 = &C.full[(size_t)x2 * W];
            for (int j = 0; j < W; ++j) { c2[j] = A0[j] & a2[j]; f2[j] = F0[j] & g2[j]; }
            for (int j = 0; j < (x2 >> 6); ++j) c2[j] = 0;
            c2[x2 >> 6] &= (~0ULL) << (x2 & 63);
            rec(3, x, p2, 1, 1, c2, f2, cand, fl);
        }
        flush();
    }
    // depth d: choose x[d] from cand(d-1); r = current run length, P = prod of completed-run factorials
    void rec(int d, int* x, u128 pre, int r, u64 P, const u64* cprev, const u64* fprev,
             std::vector<u64>& cand, std::vector<u64>& fl) {
        const Colour& C = *c;
        int prev = x[d - 1];
        if (d == 7) {
            // leaves x7 in cprev (already restricted to >= x6)
            u64 coefNe = 720 / (P * FACT[r]);
            u64 coefEq = 720 / (P * FACT[r + 1]);
            int wp = prev >> 6;
            u64 nfull = 0;
            bool eq = (cprev[wp] >> (prev & 63)) & 1;
            for (int j = wp; j < W; ++j) {
                u64 cb = cprev[j];
                if (j == wp) cb &= ~(1ULL << (prev & 63));
                u64 fb = cb & fprev[j];
                nfull += __builtin_popcountll(fb);
                u64 nb = cb & ~fb;
                while (nb) {
                    int x7 = j * 64 + __builtin_ctzll(nb); nb &= nb - 1;
                    u128 k = pre + C.code[x7];
                    for (int i = 2; i <= 6; ++i) k += C.code[x[i] ^ x7];
                    add(k, coefNe);
                }
            }
            if (nfull) add(pre, (u128)nfull * coefNe);
            if (eq) {
                int x7 = prev;
                u128 k = pre + C.code[x7] + C.code[0];
                for (int i = 2; i <= 5; ++i) k += C.code[x[i] ^ x7];
                add(k, coefEq);
            }
            return;
        }
        u64* cn = &cand[(size_t)(d - 2) * W];
        u64* fn = &fl[(size_t)(d - 2) * W];
        int wp = prev >> 6;
        for (int jd = wp; jd < W; ++jd) {
            u64 bitsd = cprev[jd];
            while (bitsd) {
                int xd = jd * 64 + __builtin_ctzll(bitsd); bitsd &= bitsd - 1;
                x[d] = xd;
                u128 p = pre + C.code[xd];
                for (int i = 2; i < d; ++i) p += C.code[x[i] ^ xd];
                int r2; u64 P2;
                if (xd == prev) { r2 = r + 1; P2 = P; } else { r2 = 1; P2 = P * FACT[r]; }
                const u64* ad = &C.adj[(size_t)xd * W]; const u64* gd = &C.full[(size_t)xd * W];
                int wd = xd >> 6;
                for (int j = wd; j < W; ++j) { cn[j] = cprev[j] & ad[j]; fn[j] = fprev[j] & gd[j]; }
                for (int j = wp; j < wd; ++j) cn[j] = 0;
                cn[wd] &= (~0ULL) << (xd & 63);
                rec(d + 1, x, p, r2, P2, cn, fn, cand, fl);
            }
        }
    }
};

static void print_u128(u128 v) {
    char buf[64]; int i = 63; buf[i] = 0;
    if (v == 0) { printf("0"); return; }
    while (v) { buf[--i] = '0' + (int)(v % 10); v /= 10; }
    printf("%s", buf + i);
}

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "usage: v2_vertex cert.txt [threads]\n"); return 1; }
    int nth = argc > 2 ? atoi(argv[2]) : 2;
    FILE* f = fopen(argv[1], "r");
    if (!f) { perror("open"); return 1; }
    unsigned long long Dll;
    if (fscanf(f, "%d %llu", &n, &Dll) != 2) return 1;
    N = 1 << n; W = N < 64 ? 1 : N / 64;
    std::vector<u64> A(N);
    for (int i = 0; i < N; ++i) { unsigned long long v; if (fscanf(f, "%llu", &v) != 1) { fprintf(stderr, "short\n"); return 1; } if (v > Dll) { fprintf(stderr, "range\n"); return 1; } A[i] = v; }
    fclose(f);

    printf("n %d D %llu\n", n, Dll);
    for (int col = 0; col < 2; ++col) {
        Colour C; C.D = Dll; C.a.resize(N);
        for (int z = 0; z < N; ++z) C.a[z] = col == 0 ? A[z] : Dll - A[z];
        build(C);
        std::vector<Worker> ws(nth);
        std::vector<std::thread> th;
        for (int t = 0; t < nth; ++t) { ws[t].c = &C; th.emplace_back([&ws, t, nth]() { ws[t].run(t, N, nth); }); }
        for (auto& tt : th) tt.join();
        Tally tot;
        for (auto& w : ws) for (auto& kv : w.tally) tot[kv.first] += kv.second;
        std::vector<std::pair<std::vector<int>, u128>> rows;
        for (auto& kv : tot) {
            std::vector<int> e(C.vals.size());
            for (size_t i = 0; i < C.vals.size(); ++i) e[i] = (int)((kv.first >> (BITS * i)) & 63);
            rows.push_back({e, kv.second});
        }
        std::sort(rows.begin(), rows.end());
        printf("colour %s classes %zu terms %zu\n", col == 0 ? "red" : "blue", C.vals.size(), rows.size());
        printf("values");
        for (auto v : C.vals) printf(" %llu", (unsigned long long)v);
        printf("\n");
        for (auto& rw : rows) { for (int e : rw.first) printf("%d ", e); print_u128(rw.second); printf("\n"); }
        printf("end\n");
        fflush(stdout);
    }
    return 0;
}
