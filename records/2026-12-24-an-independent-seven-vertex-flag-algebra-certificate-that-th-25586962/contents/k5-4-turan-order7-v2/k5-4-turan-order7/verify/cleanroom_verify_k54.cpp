// Independent clean-room zero-float C++17 verifier for the Order-7 certificate
//   pi(K_5^(4)) <= bound_num / bound_den
// Written separately (no code shared with verify_k54_exact.cpp).
// Build: clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread cleanroom_verify_k54.cpp -o cleanroom_verify_k54
//
// Design choices that differ from verify_k54_exact.cpp:
//  * 4-edges indexed through vertex bitmasks (vmask -> edge index), not 4D tables.
//  * Raw labelled 7-graph count obtained by BRUTE FORCE over all 2^35 edge masks.
//  * 6->7 extension pruned by MAXIMUM degree of the new vertex (verify_k54_exact.cpp uses minimum).
//  * Canonical form uses a different vertex invariant (degree, pair-codegree multiset,
//    triple-codegree histogram).
//  * Flag indices defined semantically (rank of orbit representative), group actions
//    rebuilt from first principles.
//  * Literal 5,040-permutation evaluation with RAW (un-symmetrised) Q_b on 120 graphs.
//  * Extra lower-bound consistency check against Giraud's 11/16 construction (exact limit
//    sampling distribution) in addition to the 2-part parity construction.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>

using i128 = __int128_t;
using u128 = __uint128_t;

static std::string dec(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0;
    u128 v = neg ? (u128)(-(x + 1)) + 1 : (u128)x;
    std::string s;
    while (v) { s.push_back(char('0' + int(v % 10))); v /= 10; }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}
static inline void guard(i128 x, const char* w) {
    const i128 B = (i128)100000000000000000LL * (i128)100000000000000000LL;
    if (x > B || x < -B) { std::cerr << "OVERFLOW GUARD " << w << "\n"; std::exit(2); }
}

// ---------------------------------------------------------------- strict JSON
struct Cert {
    int64_t order = -1, bnum = 0, bden = 0, scale = 0, comb = 0;
    bool h_order = false, h_bnum = false, h_bden = false, h_scale = false, h_comb = false, h_fac = false;
    std::vector<std::pair<int, std::vector<int64_t>>> fac;
};
class J {
    const std::string& s; size_t i = 0;
    [[noreturn]] void die(const std::string& m) { std::cerr << "STRICT_JSON_ERROR@" << i << ": " << m << "\n"; std::exit(1); }
    void ws() { while (i < s.size() && (s[i]==' '||s[i]=='\n'||s[i]=='\r'||s[i]=='\t')) ++i; }
    void eat(char c) { ws(); if (i >= s.size() || s[i] != c) die(std::string("expected ") + c); ++i; }
    bool at(char c) { ws(); return i < s.size() && s[i] == c; }
    std::string str() {
        eat('"'); std::string o;
        while (i < s.size() && s[i] != '"') { if (s[i] == '\\') { ++i; if (i >= s.size()) die("esc"); } o.push_back(s[i++]); }
        eat('"'); return o;
    }
    int64_t num() {
        ws(); bool neg = false;
        if (i < s.size() && s[i] == '-') { neg = true; ++i; }
        if (i >= s.size() || s[i] < '0' || s[i] > '9') die("digit");
        if (s[i] == '0' && i + 1 < s.size() && s[i+1] >= '0' && s[i+1] <= '9') die("leading zero");
        u128 a = 0;
        while (i < s.size() && s[i] >= '0' && s[i] <= '9') { a = a * 10 + (u128)(s[i] - '0'); if (a > (u128)std::numeric_limits<int64_t>::max()) die("overflow"); ++i; }
        if (i < s.size() && (s[i]=='.'||s[i]=='e'||s[i]=='E')) die("float literal forbidden");
        return neg ? -(int64_t)a : (int64_t)a;
    }
    void skip() {
        ws(); if (i >= s.size()) die("eof");
        char c = s[i];
        if (c == '"') { str(); return; }
        if (c == '{') { ++i; if (at('}')) { ++i; return; } for (;;) { str(); eat(':'); skip(); if (at(',')) { ++i; continue; } eat('}'); return; } }
        if (c == '[') { ++i; if (at(']')) { ++i; return; } for (;;) { skip(); if (at(',')) { ++i; continue; } eat(']'); return; } }
        if (c == '-' || (c >= '0' && c <= '9')) { num(); return; }
        if (!s.compare(i, 4, "true")) { i += 4; return; }
        if (!s.compare(i, 5, "false")) { i += 5; return; }
        if (!s.compare(i, 4, "null")) { i += 4; return; }
        die("token");
    }
public:
    explicit J(const std::string& t) : s(t) {}
    Cert parse() {
        Cert c; std::unordered_set<std::string> seen;
        eat('{');
        if (!at('}')) for (;;) {
            std::string k = str();
            if (!seen.insert(k).second) die("duplicate key " + k);
            eat(':');
            if (k == "order") { c.order = num(); c.h_order = true; }
            else if (k == "bound_num") { c.bnum = num(); c.h_bnum = true; }
            else if (k == "bound_den") { c.bden = num(); c.h_bden = true; }
            else if (k == "factor_scale") { c.scale = num(); c.h_scale = true; }
            else if (k == "comb_denom") { c.comb = num(); c.h_comb = true; }
            else if (k == "psd_factors") {
                c.h_fac = true; eat('[');
                if (!at(']')) for (;;) {
                    eat('{'); int b = -1; bool hb = false, hv = false; std::vector<int64_t> v;
                    std::unordered_set<std::string> fk;
                    if (!at('}')) for (;;) {
                        std::string f = str();
                        if (!fk.insert(f).second) die("duplicate factor key");
                        eat(':');
                        if (f == "block") { b = (int)num(); hb = true; }
                        else if (f == "vec") { hv = true; eat('['); if (!at(']')) for (;;) { v.push_back(num()); if (at(',')) { ++i; continue; } break; } eat(']'); }
                        else skip();
                        if (at(',')) { ++i; continue; } break;
                    }
                    eat('}');
                    if (!hb || !hv) die("factor missing block/vec");
                    c.fac.push_back({b, std::move(v)});
                    if (at(',')) { ++i; continue; } break;
                }
                eat(']');
            } else skip();
            if (at(',')) { ++i; continue; } break;
        }
        eat('}'); ws();
        if (i != s.size()) die("trailing data");
        if (!c.h_order || !c.h_bnum || !c.h_bden || !c.h_scale || !c.h_comb || !c.h_fac) die("missing key");
        return c;
    }
};

// ---------------------------------------------------------------- combinatorics
struct Eng {
    // vertex-bitmask indexing
    int E7[128], E7v[35];      // 4-subsets of [7], lex order
    int E6[64], E6v[15];       // 4-subsets of [6]
    int T6[64], T6v[20];       // 3-subsets of [6]
    int E5[32], E5v[5];        // 4-subsets of [5]
    int T5[32], T5v[10];       // 3-subsets of [5]
    uint64_t K5in7[21];        // the 5 edges of each 5-subset of [7]
    uint32_t K5in6[6];

    // (3,5)
    int idx35[32]; int d35 = 0; std::vector<std::vector<int>> g35;
    // (5,6)
    int idx56[5][1024]; int d56[5]; std::vector<std::vector<int>> g56[5];
    int relabel5[32][5]; // for each 5-vertex mask m (K5-free), a perm s with s(m) = (1<<popcount)-1 ; s maps old label -> new label
    int bdim[7];

    std::vector<i128> Qr[7], Qt[7];
    bool act[7];
    i128 S2 = 0;

    static int rank_lex(int /*n*/, int) { return 0; }

    void init() {
        auto build = [](int n, int k, int* fwd, int* inv) {
            for (int m = 0; m < (1 << n); ++m) fwd[m] = -1;
            int c = 0;
            // lex order over sorted k-tuples
            std::vector<int> idx(k);
            for (int i = 0; i < k; ++i) idx[i] = i;
            while (true) {
                int vm = 0; for (int v : idx) vm |= 1 << v;
                fwd[vm] = c; inv[c] = vm; ++c;
                int p = k - 1;
                while (p >= 0 && idx[p] == n - k + p) --p;
                if (p < 0) break;
                ++idx[p];
                for (int q = p + 1; q < k; ++q) idx[q] = idx[q-1] + 1;
            }
        };
        build(7, 4, E7, E7v); build(6, 4, E6, E6v); build(6, 3, T6, T6v);
        build(5, 4, E5, E5v); build(5, 3, T5, T5v);
        { int c = 0;
          for (int vm = 0; vm < 128; ++vm) if (__builtin_popcount(vm) == 5) {
              uint64_t m = 0;
              for (int e = 0; e < 35; ++e) if ((E7v[e] & vm) == E7v[e]) m |= 1ULL << e;
              K5in7[c++] = m;
          }
          if (c != 21) std::exit(9); }
        { int c = 0;
          for (int vm = 0; vm < 64; ++vm) if (__builtin_popcount(vm) == 5) {
              uint32_t m = 0;
              for (int e = 0; e < 15; ++e) if ((E6v[e] & vm) == E6v[e]) m |= 1u << e;
              K5in6[c++] = m;
          } }

        // relabel a 5-vertex 4-graph mask by permutation s (old vertex i -> new s[i])
        auto relab5 = [&](int m, const int* sp) {
            int r = 0;
            for (int e = 0; e < 5; ++e) if ((m >> e) & 1) {
                int vm = E5v[e], nv = 0;
                for (int v = 0; v < 5; ++v) if ((vm >> v) & 1) nv |= 1 << sp[v];
                r |= 1 << E5[nv];
            }
            return r;
        };
        std::vector<std::array<int,5>> S5;
        { std::array<int,5> p = {0,1,2,3,4}; do S5.push_back(p); while (std::next_permutation(p.begin(), p.end())); }

        // (3,5): flags = 5-bit masks (roots 0,1,2 ; free 3,4), not all 5 edges, modulo swap(3,4)
        { int sw[5] = {0,1,2,4,3};
          std::vector<int> reps;
          for (int m = 0; m < 31; ++m) { int r = std::min(m, relab5(m, sw)); reps.push_back(r); }
          std::vector<int> u = reps; std::sort(u.begin(), u.end()); u.erase(std::unique(u.begin(), u.end()), u.end());
          d35 = (int)u.size();
          for (int m = 0; m < 32; ++m) idx35[m] = -1;
          for (int m = 0; m < 31; ++m) idx35[m] = int(std::lower_bound(u.begin(), u.end(), reps[m]) - u.begin());
          for (const auto& p : S5) {
              if (p[3] != 3 || p[4] != 4) continue; // permutations of the roots only
              std::vector<int> a(d35);
              for (int f = 0; f < d35; ++f) a[f] = idx35[relab5(u[f], p.data())];
              g35.push_back(a);
          }
        }
        // relabel5 table
        for (int m = 0; m < 31; ++m) {
            int t = __builtin_popcount(m), target = (1 << t) - 1; bool ok = false;
            for (const auto& p : S5) if (relab5(m, p.data()) == target) { for (int v = 0; v < 5; ++v) relabel5[m][v] = p[v]; ok = true; break; }
            if (!ok) { std::cerr << "relabel fail\n"; std::exit(9); }
        }
        // (5,6): type t = mask (1<<t)-1 ; flag = 10-bit link set of new vertex 5 (triple j of [5] + vertex 5)
        for (int t = 0; t < 5; ++t) {
            int ty = (1 << t) - 1;
            std::vector<int> valid;
            for (int x = 0; x < 1024; ++x) {
                bool bad = false;
                for (int e = 0; e < 5 && !bad; ++e) if ((ty >> e) & 1) {
                    int vm = E5v[e]; bool all = true;
                    for (int j = 0; j < 10; ++j) if ((T5v[j] & vm) == T5v[j] && !((x >> j) & 1)) all = false;
                    if (all) bad = true;
                }
                idx56[t][x] = bad ? -1 : (int)valid.size();
                if (!bad) valid.push_back(x);
            }
            d56[t] = (int)valid.size();
            for (const auto& p : S5) {
                if (relab5(ty, p.data()) != ty) continue;
                std::vector<int> a(d56[t]);
                for (int f = 0; f < d56[t]; ++f) {
                    int x = valid[f], y = 0;
                    for (int j = 0; j < 10; ++j) if ((x >> j) & 1) {
                        int vm = T5v[j], nv = 0;
                        for (int v = 0; v < 5; ++v) if ((vm >> v) & 1) nv |= 1 << p[v];
                        y |= 1 << T5[nv];
                    }
                    a[f] = idx56[t][y];
                    if (a[f] < 0) { std::cerr << "aut action fail\n"; std::exit(9); }
                }
                g56[t].push_back(a);
            }
        }
        bdim[0] = 2; bdim[1] = d35; for (int t = 0; t < 5; ++t) bdim[2+t] = d56[t];
    }

    void load(const Cert& c) {
        if (c.order != 7 || c.comb != 2520 || c.bnum <= 0 || c.bden <= 0 || c.scale <= 0) { std::cerr << "BAD_HEADER\n"; std::exit(1); }
        S2 = (i128)c.scale * c.scale;
        for (int b = 0; b < 7; ++b) { Qr[b].assign((size_t)bdim[b]*bdim[b], 0); Qt[b].assign((size_t)bdim[b]*bdim[b], 0); }
        for (const auto& [b, u] : c.fac) {
            if (b < 0 || b > 6) { std::cerr << "BAD_BLOCK\n"; std::exit(1); }
            int d = bdim[b];
            if ((int)u.size() != d) { std::cerr << "BAD_DIM block " << b << "\n"; std::exit(1); }
            for (int i = 0; i < d; ++i) if (u[i]) for (int j = 0; j < d; ++j) Qr[b][(size_t)i*d + j] += (i128)u[i] * u[j];
        }
        auto orb = [](int d, const std::vector<i128>& M, std::vector<i128>& O, const std::vector<std::vector<int>>& G) {
            for (const auto& a : G) for (int i = 0; i < d; ++i) for (int j = 0; j < d; ++j) O[(size_t)i*d + j] += M[(size_t)a[i]*d + a[j]];
        };
        Qt[0] = Qr[0];
        orb(d35, Qr[1], Qt[1], g35);
        for (int t = 0; t < 5; ++t) orb(d56[t], Qr[2+t], Qt[2+t], g56[t]);
        for (int b = 0; b < 7; ++b) { act[b] = false; for (i128 v : Qt[b]) { guard(v, "Qt"); if (v) act[b] = true; } }
    }

    inline bool has(uint64_t m, int vm) const { return (m >> E7[vm]) & 1; }

    // 5-vertex induced mask: verts v[0..4] relabelled 0..4 in given order
    inline int ind5(uint64_t m, const int* v) const {
        int r = 0;
        for (int e = 0; e < 5; ++e) {
            int vm = E5v[e], g = 0;
            for (int q = 0; q < 5; ++q) if ((vm >> q) & 1) g |= 1 << v[q];
            if (has(m, g)) r |= 1 << e;
        }
        return r;
    }
    // link of vertex z w.r.t. labelled roots v[0..4]
    inline int link5(uint64_t m, const int* v, int z) const {
        int r = 0;
        for (int j = 0; j < 10; ++j) {
            int vm = T5v[j], g = 1 << z;
            for (int q = 0; q < 5; ++q) if ((vm >> q) & 1) g |= 1 << v[q];
            if (has(m, g)) r |= 1 << j;
        }
        return r;
    }

    // Fast evaluator: returns 2520*S^2*Phi(m)
    i128 fast(uint64_t m) const {
        i128 val = (i128)72 * S2 * __builtin_popcountll(m);
        if (act[0]) {
            i128 a = 0;
            for (int v = 0; v < 7; ++v) {
                int rest = 127 & ~(1 << v);
                int low = __builtin_ctz(rest);
                for (int A = rest; A; A = (A - 1) & rest) {
                    if (__builtin_popcount(A) != 3 || !((A >> low) & 1)) continue;
                    int B = rest & ~A;
                    a += Qt[0][(has(m, A | (1 << v)) ? 2 : 0) + (has(m, B | (1 << v)) ? 1 : 0)];
                }
            }
            val += 36 * a;
        }
        if (act[1]) {
            i128 a = 0;
            for (int R = 0; R < 128; ++R) {
                if (__builtin_popcount(R) != 3) continue;
                int r[3], k = 0; for (int v = 0; v < 7; ++v) if ((R >> v) & 1) r[k++] = v;
                int o[4]; k = 0; for (int v = 0; v < 7; ++v) if (!((R >> v) & 1)) o[k++] = v;
                const int pr[3][4] = {{0,1,2,3},{0,2,1,3},{0,3,1,2}};
                for (int s = 0; s < 3; ++s) {
                    int vA[5] = {r[0], r[1], r[2], o[pr[s][0]], o[pr[s][1]]};
                    int vB[5] = {r[0], r[1], r[2], o[pr[s][2]], o[pr[s][3]]};
                    a += Qt[1][(size_t)idx35[ind5(m, vA)] * d35 + idx35[ind5(m, vB)]];
                }
            }
            val += 4 * a;
        }
        {
            i128 a = 0;
            for (int x = 0; x < 7; ++x) for (int y = x + 1; y < 7; ++y) {
                int r[5], k = 0; for (int v = 0; v < 7; ++v) if (v != x && v != y) r[k++] = v;
                int mm = ind5(m, r);
                int t = __builtin_popcount(mm);
                if (t == 5 || !act[2+t]) continue;
                int lab[5]; for (int q = 0; q < 5; ++q) lab[relabel5[mm][q]] = r[q];  // new label -> vertex
                int fx = idx56[t][link5(m, lab, x)], fy = idx56[t][link5(m, lab, y)];
                a += Qt[2+t][(size_t)fx * d56[t] + fy];
            }
            val += a;
        }
        guard(val, "fast");
        return val;
    }

    // Literal 5040-permutation sum with RAW Q: returns 5040*S^2*Phi(m)
    i128 literal(uint64_t m) const {
        i128 s = (i128)144 * S2 * __builtin_popcountll(m);
        int p[7] = {0,1,2,3,4,5,6};
        do {
            s += Qr[0][(has(m, (1<<p[0])|(1<<p[1])|(1<<p[2])|(1<<p[3])) ? 2 : 0) + (has(m, (1<<p[0])|(1<<p[4])|(1<<p[5])|(1<<p[6])) ? 1 : 0)];
            int vA[5] = {p[0],p[1],p[2],p[3],p[4]}, vB[5] = {p[0],p[1],p[2],p[5],p[6]};
            s += Qr[1][(size_t)idx35[ind5(m, vA)] * d35 + idx35[ind5(m, vB)]];
            int mm = ind5(m, vA); int t = __builtin_popcount(mm);
            if (t < 5 && mm == (1 << t) - 1) {
                int fx = idx56[t][link5(m, vA, p[5])], fy = idx56[t][link5(m, vA, p[6])];
                s += Qr[2+t][(size_t)fx * d56[t] + fy];
            }
        } while (std::next_permutation(p, p + 7));
        return s;
    }

    bool k5free7(uint64_t m) const { for (int k = 0; k < 21; ++k) if ((m & K5in7[k]) == K5in7[k]) return false; return true; }

    uint64_t perm7(uint64_t m, const int* p) const {
        uint64_t r = 0;
        while (m) { int e = __builtin_ctzll(m); m &= m - 1; int vm = E7v[e], nv = 0; for (int v = 0; v < 7; ++v) if ((vm >> v) & 1) nv |= 1 << p[v]; r |= 1ULL << E7[nv]; }
        return r;
    }

    std::pair<uint64_t,int> canon(uint64_t m) const {
        int deg[7] = {0}, pc[7][7] = {{0}}, tc[128] = {0};
        for (uint64_t t = m; t; t &= t - 1) {
            int vm = E7v[__builtin_ctzll(t)];
            for (int a = 0; a < 7; ++a) if ((vm >> a) & 1) { ++deg[a]; for (int b = a+1; b < 7; ++b) if ((vm >> b) & 1) { ++pc[a][b]; ++pc[b][a]; } }
            for (int a = 0; a < 7; ++a) if ((vm >> a) & 1) ++tc[vm & ~(1 << a)];
        }
        uint64_t key[7];
        for (int v = 0; v < 7; ++v) {
            int c[6], k = 0; for (int u = 0; u < 7; ++u) if (u != v) c[k++] = pc[v][u];
            std::sort(c, c + 6);
            int hist[5] = {0};
            for (int T = 0; T < 128; ++T) if (__builtin_popcount(T) == 3 && ((T >> v) & 1)) ++hist[tc[T]];
            uint64_t kk = (uint64_t)deg[v];
            for (int i = 0; i < 6; ++i) kk = (kk << 4) | (uint64_t)c[i];
            for (int i = 0; i < 5; ++i) kk = (kk << 4) | (uint64_t)hist[i];
            key[v] = kk;
        }
        int ord[7] = {0,1,2,3,4,5,6};
        std::sort(ord, ord + 7, [&](int a, int b) { return key[a] < key[b] || (key[a] == key[b] && a < b); });
        int st[8], nc = 0; st[0] = 0;
        for (int i = 1; i < 7; ++i) if (key[ord[i]] != key[ord[i-1]]) st[++nc] = i;
        st[++nc] = 7;
        uint64_t best = ~0ULL; int cnt = 0; int p[7];
        auto rec = [&](auto& self, int c) -> void {
            if (c == nc) {
                for (int pos = 0; pos < 7; ++pos) p[ord[pos]] = pos;
                uint64_t r = perm7(m, p);
                if (r < best) { best = r; cnt = 1; } else if (r == best) ++cnt;
                return;
            }
            std::sort(ord + st[c], ord + st[c+1]);
            do self(self, c + 1); while (std::next_permutation(ord + st[c], ord + st[c+1]));
        };
        rec(rec, 0);
        return {best, cnt};
    }
    int aut_bf(uint64_t m) const { int p[7] = {0,1,2,3,4,5,6}, c = 0; do if (perm7(m, p) == m) ++c; while (std::next_permutation(p, p + 7)); return c; }
};

int main(int argc, char** argv) {
    if (argc < 2) { std::cerr << "usage: cleanroom_verify_k54 cert.json [--threads N] [--skip-bruteforce]\n"; return 1; }
    int T = 12; bool skip_bf = false;
    for (int i = 2; i < argc; ++i) { std::string a = argv[i]; if (a == "--threads" && i + 1 < argc) T = std::atoi(argv[++i]); else if (a == "--skip-bruteforce") skip_bf = true; }
    auto t0 = std::chrono::steady_clock::now();
    std::ifstream f(argv[1]); if (!f) { std::cerr << "cannot open\n"; return 1; }
    std::stringstream ss; ss << f.rdbuf(); std::string txt = ss.str();
    Cert c = J(txt).parse();
    Eng E; E.init(); E.load(c);
    std::cout << "block_dims=" << E.bdim[0] << "," << E.bdim[1] << "," << E.bdim[2] << "," << E.bdim[3] << "," << E.bdim[4] << "," << E.bdim[5] << "," << E.bdim[6] << "\n";
    std::cout << "aut_sizes=1," << E.g35.size() << "," << E.g56[0].size() << "," << E.g56[1].size() << "," << E.g56[2].size() << "," << E.g56[3].size() << "," << E.g56[4].size() << "\n";

    // ---- A: brute-force labelled count over all 2^35 masks
    uint64_t bf_raw = 0;
    if (!skip_bf) {
        std::vector<uint64_t> part(T, 0);
        std::atomic<uint64_t> nxt{0};
        const uint64_t TOT = 1ULL << 35, CH = 1ULL << 24;
        std::vector<std::thread> th;
        for (int t = 0; t < T; ++t) th.emplace_back([&, t]() {
            uint64_t loc = 0;
            for (;;) {
                uint64_t s0 = nxt.fetch_add(CH); if (s0 >= TOT) break;
                for (uint64_t m = s0; m < s0 + CH; ++m) if (E.k5free7(m)) ++loc;
            }
            part[t] = loc;
        });
        for (auto& x : th) x.join();
        for (auto v : part) bf_raw += v;
    }
    auto t1 = std::chrono::steady_clock::now();

    // ---- B: canonical 6-graphs (all 2^15)
    std::vector<std::array<int,6>> S6; { std::array<int,6> p = {0,1,2,3,4,5}; do S6.push_back(p); while (std::next_permutation(p.begin(), p.end())); }
    auto perm6 = [&](uint32_t m, const std::array<int,6>& p) { uint32_t r = 0; for (int e = 0; e < 15; ++e) if ((m >> e) & 1) { int vm = E.E6v[e], nv = 0; for (int v = 0; v < 6; ++v) if ((vm >> v) & 1) nv |= 1 << p[v]; r |= 1u << E.E6[nv]; } return r; };
    std::vector<uint8_t> seen6(1 << 15, 0);
    std::vector<uint32_t> c6; std::vector<int> a6; uint64_t free6 = 0, orb6 = 0;
    for (uint32_t m = 0; m < (1u << 15); ++m) {
        bool ok = true; for (int k = 0; k < 6; ++k) if ((m & E.K5in6[k]) == E.K5in6[k]) ok = false;
        if (!ok) continue; ++free6;
        if (seen6[m]) continue;
        int a = 0; for (const auto& p : S6) { uint32_t r = perm6(m, p); seen6[r] = 1; if (r == m) ++a; }
        c6.push_back(m); a6.push_back(a); orb6 += 720 / a;
    }
    // ---- C: 6->7 extension with MAX-degree pruning on new vertex 6
    int e6to7[15], t6to7[20];
    for (int e = 0; e < 15; ++e) e6to7[e] = E.E7[E.E6v[e]];
    for (int j = 0; j < 20; ++j) t6to7[j] = E.E7[E.T6v[j] | 64];
    std::vector<std::vector<uint64_t>> shard(c6.size()); std::vector<uint64_t> ext_raw(c6.size(), 0);
    std::atomic<size_t> nc6{0};
    { std::vector<std::thread> th;
      for (int t = 0; t < T; ++t) th.emplace_back([&]() {
        for (;;) {
            size_t ci = nc6.fetch_add(1); if (ci >= c6.size()) break;
            uint32_t m6 = c6[ci]; uint64_t base = 0; int deg6[6] = {0};
            std::vector<uint32_t> forb;
            for (int e = 0; e < 15; ++e) if ((m6 >> e) & 1) {
                base |= 1ULL << e6to7[e];
                int vm = E.E6v[e]; uint32_t fm = 0;
                for (int j = 0; j < 20; ++j) if ((E.T6v[j] & vm) == E.T6v[j]) fm |= 1u << j;
                forb.push_back(fm);
                for (int v = 0; v < 6; ++v) if ((vm >> v) & 1) ++deg6[v];
            }
            uint32_t vt[6] = {0}; for (int j = 0; j < 20; ++j) for (int v = 0; v < 6; ++v) if ((E.T6v[j] >> v) & 1) vt[v] |= 1u << j;
            uint64_t cnt = 0; std::vector<uint64_t> loc;
            for (uint32_t x = 0; x < (1u << 20); ++x) {
                bool bad = false; for (uint32_t fm : forb) if ((x & fm) == fm) { bad = true; break; }
                if (bad) continue; ++cnt;
                int d = __builtin_popcount(x); bool mx = true;
                for (int v = 0; v < 6; ++v) if (deg6[v] + __builtin_popcount(x & vt[v]) > d) { mx = false; break; }
                if (!mx) continue;
                uint64_t m7 = base; for (uint32_t y = x; y; y &= y - 1) m7 |= 1ULL << t6to7[__builtin_ctz(y)];
                loc.push_back(E.canon(m7).first);
            }
            std::sort(loc.begin(), loc.end()); loc.erase(std::unique(loc.begin(), loc.end()), loc.end());
            shard[ci] = std::move(loc); ext_raw[ci] = cnt * (uint64_t)(720 / a6[ci]);
        }
      });
      for (auto& x : th) x.join(); }
    uint64_t ext_total = 0; std::vector<uint64_t> c7;
    for (size_t i = 0; i < c6.size(); ++i) { ext_total += ext_raw[i]; c7.insert(c7.end(), shard[i].begin(), shard[i].end()); std::vector<uint64_t>().swap(shard[i]); }
    std::sort(c7.begin(), c7.end()); c7.erase(std::unique(c7.begin(), c7.end()), c7.end());
    // orbit sums + integrity
    std::vector<uint64_t> po(T, 0); std::atomic<size_t> nx{0};
    { std::vector<std::thread> th;
      for (int t = 0; t < T; ++t) th.emplace_back([&, t]() {
        uint64_t loc = 0;
        for (;;) { size_t s0 = nx.fetch_add(4096); if (s0 >= c7.size()) break; size_t s1 = std::min(c7.size(), s0 + 4096);
          for (size_t i = s0; i < s1; ++i) { uint64_t m = c7[i]; if (!E.k5free7(m)) { std::cerr << "NON-K5-FREE\n"; std::exit(1); }
            auto [cm, a] = E.canon(m); if (cm != m || 5040 % a) { std::cerr << "CANON ERR\n"; std::exit(1); } loc += 5040 / a; } }
        po[t] = loc; });
      for (auto& x : th) x.join(); }
    uint64_t orb7 = 0; for (auto v : po) orb7 += v;
    for (int k = 0; k < 400; ++k) { uint64_t m = c7[(size_t)k * c7.size() / 400]; if (E.canon(m).second != E.aut_bf(m)) { std::cerr << "AUT BF MISMATCH\n"; return 1; } }
    auto t2 = std::chrono::steady_clock::now();

    // ---- D: exhaustive scan
    i128 bn = c.bnum, bd = c.bden, rhs = (i128)2520 * E.S2 * bn; guard(rhs, "rhs");
    struct R { uint64_t viol = 0; bool init = false; i128 mx = 0, mn = 0; uint64_t wm = 0; std::vector<std::pair<i128,uint64_t>> top; };
    std::vector<R> rs(T); std::atomic<size_t> ny{0};
    { std::vector<std::thread> th;
      for (int t = 0; t < T; ++t) th.emplace_back([&, t]() {
        R r;
        for (;;) { size_t s0 = ny.fetch_add(4096); if (s0 >= c7.size()) break; size_t s1 = std::min(c7.size(), s0 + 4096);
          for (size_t i = s0; i < s1; ++i) { uint64_t m = c7[i]; i128 v = E.fast(m); i128 l = bd * v; guard(l, "lhs");
            if (l > rhs) ++r.viol;
            if (!r.init || v > r.mx) { r.mx = v; r.wm = m; }
            if (!r.init || v < r.mn) r.mn = v;
            r.init = true;
            if (r.top.size() < 20 || v > r.top.back().first) { r.top.push_back({v, m}); std::sort(r.top.begin(), r.top.end(), [](auto& a, auto& b){ return a.first > b.first; }); if (r.top.size() > 20) r.top.pop_back(); } } }
        rs[t] = std::move(r); });
      for (auto& x : th) x.join(); }
    R tot; std::vector<std::pair<i128,uint64_t>> top;
    for (auto& r : rs) { tot.viol += r.viol; if (!r.init) continue; if (!tot.init || r.mx > tot.mx) { tot.mx = r.mx; tot.wm = r.wm; } if (!tot.init || r.mn < tot.mn) tot.mn = r.mn; tot.init = true; top.insert(top.end(), r.top.begin(), r.top.end()); }
    std::sort(top.begin(), top.end(), [](auto& a, auto& b){ return a.first > b.first; }); if (top.size() > 20) top.resize(20);
    auto t3 = std::chrono::steady_clock::now();

    // ---- E: literal 5040 cross-check (raw Q) on 120 graphs
    std::vector<uint64_t> cm;
    for (auto& kv : top) cm.push_back(kv.second);
    { int p[7] = {0,1,2,3,4,5,6}; for (int s = 0; s < 5040 && cm.size() < 30; ++s) { if (s % 499 == 11) cm.push_back(E.perm7(tot.wm, p)); std::next_permutation(p, p + 7); } }
    cm.push_back(0); cm.push_back(1);
    for (size_t k = 0; cm.size() < 120; ++k) cm.push_back(c7[(k * 32749ULL + 101ULL) % c7.size()]);
    std::atomic<int> bad{0}; std::atomic<size_t> nz{0};
    { std::vector<std::thread> th;
      for (int t = 0; t < T; ++t) th.emplace_back([&]() { for (;;) { size_t i = nz.fetch_add(1); if (i >= cm.size()) break;
          i128 fv = E.fast(cm[i]), lv = E.literal(cm[i]); if (2 * fv != lv) bad++; if (i >= 20 && i < 30 && fv != tot.mx) bad++; } });
      for (auto& x : th) x.join(); }
    if (bad) { std::cerr << "LITERAL MISMATCH " << bad.load() << "\n"; return 1; }

    // ---- F: parity construction (edge iff 1 or 3 vertices in part A), density 1/2
    i128 par = 0;
    for (int a = 0; a < 128; ++a) {
        uint64_t m = 0; for (int e = 0; e < 35; ++e) { int k = __builtin_popcount(E.E7v[e] & a); if (k == 1 || k == 3) m |= 1ULL << e; }
        if (!E.k5free7(m)) { std::cerr << "parity not K5-free\n"; return 1; }
        par += 2 * E.fast(m) - (i128)2520 * E.S2;
    }
    // ---- G: Giraud construction: sides X/Y iid 1/2; random 0/1 matrix on X x Y pairs.
    //       edge iff split (3,1)/(1,3), or split (2,2) with odd sum of the 2x2 submatrix. Density 11/16.
    i128 gir_phi = 0; i128 gir_edges = 0; uint64_t gir_samples_w = 0;
    for (int a = 0; a < 128; ++a) {
        int X[7], Y[7], nX = 0, nY = 0; for (int v = 0; v < 7; ++v) { if ((a >> v) & 1) X[nX++] = v; else Y[nY++] = v; }
        int nb = nX * nY; uint64_t w = 1ULL << (12 - nb);
        int pid[7][7]; for (int i = 0; i < nX; ++i) for (int j = 0; j < nY; ++j) pid[X[i]][Y[j]] = pid[Y[j]][X[i]] = i * nY + j;
        for (uint32_t bits = 0; bits < (1u << nb); ++bits) {
            uint64_t m = 0;
            for (int e = 0; e < 35; ++e) {
                int vm = E.E7v[e], k = __builtin_popcount(vm & a);
                if (k == 1 || k == 3) m |= 1ULL << e;
                else if (k == 2) {
                    int xs[2], ys[2], ix = 0, iy = 0;
                    for (int v = 0; v < 7; ++v) if ((vm >> v) & 1) { if ((a >> v) & 1) xs[ix++] = v; else ys[iy++] = v; }
                    int s = 0; for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) s += (bits >> pid[xs[i]][ys[j]]) & 1;
                    if (s & 1) m |= 1ULL << e;
                }
            }
            if (!E.k5free7(m)) { std::cerr << "Giraud sample not K5-free\n"; return 1; }
            gir_phi += (i128)w * E.fast(m);
            gir_edges += (i128)w * __builtin_popcountll(m);
            gir_samples_w += w;
        }
    }
    // E[|E|] = 35*11/16  <=>  16*gir_edges == 11*35*W ; E[Phi] >= 11/16 <=> 16*gir_phi >= 11*2520*S2*W
    i128 W = (i128)gir_samples_w;
    bool gir_density_ok = (16 * gir_edges == (i128)11 * 35 * W);
    i128 gir_slack = 16 * gir_phi - (i128)11 * 2520 * E.S2 * W;
    auto t4 = std::chrono::steady_clock::now();
    auto ms = [](auto a, auto b) { return (long long)std::chrono::duration_cast<std::chrono::milliseconds>(b - a).count(); };

    i128 slack = rhs - bd * tot.mx;
    std::cout << "CLEANROOM_K54_REPORT\n";
    std::cout << "bound=" << c.bnum << "/" << c.bden << " factor_scale=" << c.scale << " n_factors=" << c.fac.size() << "\n";
    std::cout << "bruteforce_raw7=" << (skip_bf ? std::string("SKIPPED") : std::to_string(bf_raw)) << "\n";
    std::cout << "canon6=" << c6.size() << " raw6=" << free6 << " orbit6=" << orb6 << "\n";
    std::cout << "canon7=" << c7.size() << " ext_raw7=" << ext_total << " orbit7=" << orb7 << "\n";
    std::cout << "aut_bf_checked=400 literal5040_checked=" << cm.size() << "\n";
    std::cout << "n_violators=" << tot.viol << "\nmax_phi_int=" << dec(tot.mx) << "\nmin_phi_int=" << dec(tot.mn) << "\nworst_mask=" << tot.wm << "\nmax_slack_int=" << dec(slack) << "\n";
    std::cout << "parity_half_sum_128=" << dec(par) << "\n";
    std::cout << "giraud_density_exact_11_16=" << (gir_density_ok ? "yes" : "NO") << " giraud_weight=" << gir_samples_w << " giraud_slack=" << dec(gir_slack) << "\n";
    std::cout << "ms: bruteforce=" << ms(t0, t1) << " enum=" << ms(t1, t2) << " scan=" << ms(t2, t3) << " checks=" << ms(t3, t4) << "\n";
    bool ok = tot.viol == 0 && slack >= 0 && par >= 0 && gir_density_ok && gir_slack >= 0 &&
              c6.size() == 122 && free6 == 27449 && orb6 == free6 && c7.size() == 3908438 &&
              orb7 == ext_total && ext_total == 19199206747ULL && (skip_bf || bf_raw == ext_total);
    std::cout << (ok ? "STATUS=PASS\n" : "STATUS=FAIL\n");
    return ok ? 0 : 1;
}
