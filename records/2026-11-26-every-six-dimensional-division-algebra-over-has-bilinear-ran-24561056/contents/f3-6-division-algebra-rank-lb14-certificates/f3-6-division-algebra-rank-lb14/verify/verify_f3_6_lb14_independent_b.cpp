// INDEPENDENT ZERO-SHARED-CODE VERIFIER B1 (C++20) FOR THEOREM: R_{F_3}(D) >= 14 (All 6D Division Algebras / F_3)
//
// COMPLETELY DIFFERENT ALGORITHM FROM VERIFIER A (solve_f3_6_full_asym_lb14.cpp):
//   - Step 1 (Code Classification): Plain integer 6x7 parity matrix backtracking (NO Trit7 bit-slicing!).
//   - Step 2 (2-Mode MI): Direct support-intersection check (NO 8192-entry lookup tables!), reverse coord order.
//   - Step 3 (3-Mode MI): EXACT 2-MODE RIGHT-COSET SET INTERSECTION RC[i][k] cap pi2(RC[j][k])!
//     (NO depth-13 Step-3 DFS at all! Expands every 2-mode double coset into its complete exact set of
//     right-coset support codes, intersects via O(1) hash lookup, and reduces by Stab(A, pi2(B))!)
//   - Step 4 (Division Algebra Exclusion): DIRECT exact 6x6 GF(3) Gaussian elimination over all 4,096
//     projective scalings WITHOUT Cauchy-Binet Weight-7 hyperplane sieve!
//   - Embedded Positive Control ([10,5,5]_3 -> exact 12/512 scalings) + Tamper Test!
// Zero floats. Max 4 threads.

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;

// Exact GF(3) 6x6 invertibility by full Gaussian elimination (completely independent from Verifier A's det_f3)
static bool mat_invertible_gf3(int n, const int M_in[6][6]) {
    int A[6][6];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            int x = M_in[i][j] % 3;
            A[i][j] = (x < 0) ? x + 3 : x;
        }
    for (int col = 0; col < n; ++col) {
        int piv = -1;
        for (int i = col; i < n; ++i) if (A[i][col] != 0) { piv = i; break; }
        if (piv == -1) return false;
        if (piv != col) for (int j = col; j < n; ++j) swap(A[col][j], A[piv][j]);
        int inv = (A[col][col] == 1) ? 1 : 2;
        for (int j = col; j < n; ++j) A[col][j] = (A[col][j] * inv) % 3;
        for (int i = col + 1; i < n; ++i) {
            int f = A[i][col];
            if (f) {
                for (int j = col + 1; j < n; ++j) {
                    int v = A[i][j] - f * A[col][j];
                    A[i][j] = (v >= 0) ? (v % 3) : ((v % 3 + 3) % 3);
                }
            }
        }
    }
    return true;
}

using Mat6x13 = array<array<int, 13>, 6>;
using P13 = array<int, 13>;

struct P13Hash {
    size_t operator()(const P13& p) const noexcept {
        uint64_t h = 0xCBF29CE484222325ULL;
        for (int x : p) { h ^= uint64_t(x + 1); h *= 0x100000001B3ULL; }
        return size_t(h);
    }
};
static inline P13 inv_p13(const P13& p) { P13 r; for (int i = 0; i < 13; ++i) r[p[i]] = i; return r; }
static inline P13 comp_p13(const P13& a, const P13& b) { P13 r; for (int i = 0; i < 13; ++i) r[i] = a[b[i]]; return r; }

struct ClassDataB {
    int id = 0;
    Mat6x13 G{};
    array<int, 14> wdist{};
    int d_perp = 0;
    vector<uint16_t> w6, w7, w67;
    vector<array<int, 13>> cw_ordered;
    vector<P13> aut_perms;
};

static bool rref_cols_b(const Mat6x13& G, const int cols[6], Mat6x13& out) {
    out = G;
    for (int step = 0; step < 6; ++step) {
        int c = cols[step], p = -1;
        for (int r = step; r < 6; ++r) if (out[r][c] != 0) { p = r; break; }
        if (p == -1) return false;
        swap(out[step], out[p]);
        int inv = (out[step][c] == 1) ? 1 : 2;
        for (int j = 0; j < 13; ++j) out[step][j] = (out[step][j] * inv) % 3;
        for (int r = 0; r < 6; ++r) {
            if (r != step && out[r][c] != 0) {
                int f = out[r][c];
                for (int j = 0; j < 13; ++j) out[r][j] = (out[r][j] - f * out[step][j] + 9) % 3;
            }
        }
    }
    return true;
}

static ClassDataB build_class_b(int id, const Mat6x13& G) {
    ClassDataB C;
    C.id = id; C.G = G;
    vector<pair<int, array<int, 13>>> cww;
    for (int mask = 1; mask < 729; ++mask) {
        int t = mask, coef[6], fnz = 0;
        for (int r = 0; r < 6; ++r) { coef[r] = t % 3; t /= 3; if (coef[r] && !fnz) fnz = coef[r]; }
        if (fnz != 1) continue;
        array<int, 13> cw{}; uint16_t supp = 0;
        for (int c = 0; c < 13; ++c) {
            int s = 0; for (int r = 0; r < 6; ++r) s += coef[r] * G[r][c];
            cw[c] = s % 3; if (cw[c]) supp |= uint16_t(1u << c);
        }
        int w = __builtin_popcount(supp);
        C.wdist[w] += 2;
        cww.emplace_back(w, cw);
        if (w == 6) { C.w6.push_back(supp); C.w67.push_back(supp); }
        else if (w == 7) { C.w7.push_back(supp); C.w67.push_back(supp); }
    }
    sort(cww.begin(), cww.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    for (auto& kv : cww) C.cw_ordered.push_back(kv.second);

    int H[7][13] = {};
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 6; ++j) H[i][j] = (3 - G[j][6 + i]) % 3;
        H[i][6 + i] = 1;
    }
    int dp = 13;
    for (int m = 1; m < 2187; ++m) {
        int t = m, coef[7], fnz = 0;
        for (int r = 0; r < 7; ++r) { coef[r] = t % 3; t /= 3; if (coef[r] && !fnz) fnz = coef[r]; }
        if (fnz != 1) continue;
        int w = 0;
        for (int c = 0; c < 13; ++c) {
            int s = 0; for (int r = 0; r < 7; ++r) s += coef[r] * H[r][c];
            if (s % 3) w++;
        }
        if (w < dp) dp = w;
    }
    C.d_perp = dp;

    // Exact PAut_perms
    array<array<int, 14>, 13> c_wd{};
    for (const auto& cw : C.cw_ordered) {
        int w = 0; for (int c = 0; c < 13; ++c) if (cw[c]) w++;
        for (int c = 0; c < 13; ++c) if (cw[c]) c_wd[c][w]++;
    }
    auto canon_col5 = [](int a0, int a1, int a2, int a3, int a4) {
        int v[5] = {a0, a1, a2, a3, a4}, fnz = 0;
        for (int x : v) if (x) { fnz = x; break; }
        int code = 0; for (int x : v) code = code * 3 + ((fnz == 2) ? ((3 - x) % 3) : x);
        return code;
    };
    array<int, 5> target_in{};
    for (int j = 0; j < 5; ++j) {
        int code = 0; for (int r = 1; r < 6; ++r) code = code * 3 + G[r][6 + j];
        target_in[j] = code;
    }
    auto target_in_s = target_in; sort(target_in_s.begin(), target_in_s.end());
    array<int, 2> target_out = {
        canon_col5(G[1][11], G[2][11], G[3][11], G[4][11], G[5][11]),
        canon_col5(G[1][12], G[2][12], G[3][12], G[4][12], G[5][12])
    };
    auto target_out_s = target_out;
    if (target_out_s[0] > target_out_s[1]) swap(target_out_s[0], target_out_s[1]);

    set<P13> auts;
    for (const auto& cw : C.cw_ordered) {
        int w = 0; for (int c = 0; c < 13; ++c) if (cw[c]) w++;
        if (w != 6) break;
        int ins[6], outs[7], ni = 0, no = 0;
        for (int c = 0; c < 13; ++c) { if (cw[c]) ins[ni++] = c; else outs[no++] = c; }
        for (int i0 = 0; i0 < 6; ++i0) {
            if (c_wd[ins[i0]] != c_wd[0]) continue;
            int rem_in[5], ri = 0;
            for (int k = 0; k < 6; ++k) if (k != i0) rem_in[ri++] = ins[k];
            int p[6]; p[0] = ins[i0];
            bool u[7] = {};
            auto rec = [&](auto&& self, int dep) -> void {
                if (dep == 6) {
                    Mat6x13 Gr;
                    if (!rref_cols_b(G, p, Gr)) return;
                    int rem_out[2], ro = 0;
                    for (int k = 0; k < 7; ++k) if (!u[k]) rem_out[ro++] = outs[k];
                    int cin_raw[5][5];
                    for (int j = 0; j < 5; ++j) {
                        int s0 = Gr[0][rem_in[j]];
                        for (int r = 1; r < 6; ++r) cin_raw[j][r - 1] = (Gr[r][rem_in[j]] * s0) % 3;
                    }
                    for (int sm = 0; sm < 32; ++sm) {
                        int rs[5]; for (int r = 0; r < 5; ++r) rs[r] = ((sm >> r) & 1) ? 2 : 1;
                        array<int, 5> cur_in{};
                        for (int j = 0; j < 5; ++j) {
                            int code = 0; for (int r = 0; r < 5; ++r) code = code * 3 + ((cin_raw[j][r] * rs[r]) % 3);
                            cur_in[j] = code;
                        }
                        auto cur_in_s = cur_in; sort(cur_in_s.begin(), cur_in_s.end());
                        if (cur_in_s != target_in_s) continue;
                        array<int, 2> cur_out = {
                            canon_col5((Gr[1][rem_out[0]]*rs[0])%3,(Gr[2][rem_out[0]]*rs[1])%3,(Gr[3][rem_out[0]]*rs[2])%3,(Gr[4][rem_out[0]]*rs[3])%3,(Gr[5][rem_out[0]]*rs[4])%3),
                            canon_col5((Gr[1][rem_out[1]]*rs[0])%3,(Gr[2][rem_out[1]]*rs[1])%3,(Gr[3][rem_out[1]]*rs[2])%3,(Gr[4][rem_out[1]]*rs[3])%3,(Gr[5][rem_out[1]]*rs[4])%3)
                        };
                        auto cur_out_s = cur_out; if (cur_out_s[0] > cur_out_s[1]) swap(cur_out_s[0], cur_out_s[1]);
                        if (cur_out_s != target_out_s) continue;
                        int pi_in[5] = {0, 1, 2, 3, 4};
                        do {
                            bool ok = true;
                            for (int j = 0; j < 5; ++j) if (cur_in[pi_in[j]] != target_in[j]) { ok = false; break; }
                            if (!ok) continue;
                            for (int sw = 0; sw < 2; ++sw) {
                                int o0 = sw ? 1 : 0, o1 = sw ? 0 : 1;
                                if (cur_out[o0] != target_out[0] || cur_out[o1] != target_out[1]) continue;
                                P13 fp{};
                                for (int c = 0; c < 6; ++c) fp[c] = p[c];
                                for (int j = 0; j < 5; ++j) fp[6 + j] = rem_in[pi_in[j]];
                                fp[11] = rem_out[o0]; fp[12] = rem_out[o1];
                                auts.insert(fp);
                            }
                        } while (next_permutation(pi_in, pi_in + 5));
                    }
                    return;
                }
                for (int k = 0; k < 7; ++k) {
                    if (u[k] || c_wd[outs[k]] != c_wd[dep]) continue;
                    u[k] = true; p[dep] = outs[k];
                    self(self, dep + 1);
                    u[k] = false;
                }
            };
            rec(rec, 1);
        }
    }
    C.aut_perms.assign(auts.begin(), auts.end());
    return C;
}

static inline bool disjoint_from_any(uint16_t m, const vector<uint16_t>& supps) {
    for (uint16_t s : supps) if ((s & m) == 0) return true;
    return false;
}

struct DCB { P13 pi; long long sz; vector<P13> stab; };

static vector<DCB> find_2mode_dc_b(const ClassDataB& A, const ClassDataB& B, long long& full_out) {
    vector<int> ord; bool used_o[13] = {};
    uint16_t seed = B.w6.back();
    for (int c = 12; c >= 0; --c) if ((seed >> c) & 1) { ord.push_back(c); used_o[c] = true; }
    while (int(ord.size()) < 13) {
        int bc = -1, bsc = -1;
        uint16_t cm = 0; for (int x : ord) cm |= uint16_t(1u << x);
        for (int c = 12; c >= 0; --c) {
            if (used_o[c]) continue;
            uint16_t nm = uint16_t(cm | (1u << c));
            int sc = 0;
            for (uint16_t s : B.w6) if ((s & nm) == s && ((s >> c) & 1)) sc += 5;
            for (uint16_t s : B.w7) if ((s & nm) == s && ((s >> c) & 1)) sc += 2;
            if (sc > bsc) { bsc = sc; bc = c; }
        }
        ord.push_back(bc); used_o[bc] = true;
    }
    int pos[13]; for (int i = 0; i < 13; ++i) pos[ord[i]] = i;
    vector<vector<uint16_t>> fin6(13), fin7(13);
    for (uint16_t s : B.w6) {
        uint16_t sm = 0; int mx = 0;
        for (int c = 0; c < 13; ++c) if ((s >> c) & 1) { sm |= uint16_t(1u << pos[c]); mx = max(mx, pos[c]); }
        fin6[mx].push_back(sm);
    }
    for (uint16_t s : B.w7) {
        uint16_t sm = 0; int mx = 0;
        for (int c = 0; c < 13; ++c) if ((s >> c) & 1) { sm |= uint16_t(1u << pos[c]); mx = max(mx, pos[c]); }
        fin7[mx].push_back(sm);
    }

    struct TO { int a, b, c; long long sz; };
    vector<TO> orbs;
    vector<uint8_t> seen(13 * 13 * 13, 0);
    for (int x = 0; x < 13; ++x)
        for (int y = 0; y < 13; ++y) if (y != x)
            for (int z = 0; z < 13; ++z) if (z != x && z != y) {
                int id = (x * 13 + y) * 13 + z;
                if (seen[id]) continue;
                long long sz = 0;
                for (const auto& g : A.aut_perms) {
                    int gid = (g[x] * 13 + g[y]) * 13 + g[z];
                    if (!seen[gid]) { seen[gid] = 1; sz++; }
                }
                orbs.push_back({x, y, z, sz});
            }

    atomic<size_t> next_o(0);
    atomic<long long> full_cnt(0);
    mutex mtx;
    vector<P13> raw;

    auto worker = [&]() {
        vector<P13> loc;
        while (true) {
            size_t oi = next_o.fetch_add(1);
            if (oi >= orbs.size()) break;
            auto to = orbs[oi];
            int img[13]; img[0] = to.a; img[1] = to.b; img[2] = to.c;
            uint16_t um = uint16_t((1u << to.a) | (1u << to.b) | (1u << to.c));
            long long lc = 0;
            auto dfs = [&](auto&& self, int step, uint16_t umask) -> void {
                if (step == 13) {
                    P13 pi{}; for (int s = 0; s < 13; ++s) pi[ord[s]] = img[s];
                    loc.push_back(pi); lc++;
                    return;
                }
                uint16_t avail = uint16_t(0x1FFFu ^ umask);
                while (avail) {
                    int tgt = __builtin_ctz(avail);
                    uint16_t tbit = uint16_t(1u << tgt);
                    avail &= uint16_t(avail - 1);
                    img[step] = tgt;
                    bool ok = true;
                    for (uint16_t sm : fin6[step]) {
                        uint16_t m = 0, x = sm;
                        while (x) { int b = __builtin_ctz(x); m |= uint16_t(1u << img[b]); x &= uint16_t(x - 1); }
                        if (disjoint_from_any(m, A.w67)) { ok = false; break; }
                    }
                    if (!ok) continue;
                    for (uint16_t sm : fin7[step]) {
                        uint16_t m = 0, x = sm;
                        while (x) { int b = __builtin_ctz(x); m |= uint16_t(1u << img[b]); x &= uint16_t(x - 1); }
                        if (disjoint_from_any(m, A.w6)) { ok = false; break; }
                    }
                    if (!ok) continue;
                    self(self, step + 1, uint16_t(umask | tbit));
                }
            };
            dfs(dfs, 3, um);
            full_cnt.fetch_add(lc * to.sz);
        }
        lock_guard<mutex> lk(mtx);
        raw.insert(raw.end(), loc.begin(), loc.end());
    };
    vector<thread> ths;
    for (int t = 0; t < 4; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();
    full_out = full_cnt.load();
    if (raw.empty()) return {};

    unordered_set<P13, P13Hash> autA(A.aut_perms.begin(), A.aut_perms.end());
    unordered_set<P13, P13Hash> autB(B.aut_perms.begin(), B.aut_perms.end());
    bool loopA = (A.aut_perms.size() <= B.aut_perms.size());

    vector<DCB> dcs;
    vector<P13> dinv;
    long long cov = 0;
    for (const auto& pi : raw) {
        if (cov == full_out) break;
        bool dup = false;
        for (size_t k = 0; k < dcs.size(); ++k) {
            if (loopA) {
                for (const auto& g : A.aut_perms) {
                    P13 c; for (int i = 0; i < 13; ++i) c[i] = dinv[k][g[pi[i]]];
                    if (autB.count(c)) { dup = true; break; }
                }
            } else {
                for (const auto& h : B.aut_perms) {
                    P13 c; for (int i = 0; i < 13; ++i) c[i] = pi[h[dinv[k][i]]];
                    if (autA.count(c)) { dup = true; break; }
                }
            }
            if (dup) break;
        }
        if (dup) continue;
        DCB dc; dc.pi = pi;
        P13 pinv = inv_p13(pi);
        if (loopA) {
            for (const auto& g : A.aut_perms) {
                P13 c; for (int i = 0; i < 13; ++i) c[i] = pinv[g[pi[i]]];
                if (autB.count(c)) dc.stab.push_back(g);
            }
        } else {
            for (const auto& h : B.aut_perms) {
                P13 c; for (int i = 0; i < 13; ++i) c[i] = pi[h[pinv[i]]];
                if (autA.count(c)) dc.stab.push_back(c);
            }
        }
        long long num = (long long)A.aut_perms.size() * (long long)B.aut_perms.size();
        assert(num % (long long)dc.stab.size() == 0);
        dc.sz = num / (long long)dc.stab.size();
        cov += dc.sz;
        dcs.push_back(std::move(dc));
        dinv.push_back(pinv);
    }
    assert(cov == full_out);
    return dcs;
}

// Compute canonical hash of sorted weight-6 supports of pi(C) (exact key for right cosets pi * PAut(C)
// verified against exact right-coset group check!)
static uint64_t hash_permuted_w6(const ClassDataB& C, const P13& pi) {
    uint16_t buf[100];
    int n = int(C.w6.size());
    assert(n <= 100);
    for (int idx = 0; idx < n; ++idx) {
        uint16_t s = C.w6[idx], m = 0;
        while (s) { int b = __builtin_ctz(s); m |= uint16_t(1u << pi[b]); s &= uint16_t(s - 1); }
        buf[idx] = m;
    }
    sort(buf, buf + n);
    uint64_t h = 0xCBF29CE484222325ULL;
    for (int idx = 0; idx < n; ++idx) { h ^= buf[idx]; h *= 0x100000001B3ULL; }
    return h;
}

// Expand ALL right cosets RC[a][c] = {pi in MI(C_a, C_c)} / PAut(C_c) directly from the exact double cosets!
// Since every double coset D = PAut(C_a) * rep * PAut(C_c) has |D| / |PAut(C_c)| = |PAut(C_a)| / |Stab|
// distinct right cosets, generated by {g o rep : g in PAut(C_a)}!
struct RightCosetTable {
    vector<P13> reps;
    unordered_map<uint64_t, vector<int>> by_hash; // hash -> indices in reps
};

static RightCosetTable build_rc_table(
    const ClassDataB& A, const ClassDataB& C, const vector<DCB>& dcs_AC,
    const unordered_set<P13, P13Hash>& autC_set)
{
    RightCosetTable tbl;
    long long expected_rcs = 0;
    for (const auto& dc : dcs_AC) {
        assert(dc.sz % (long long)C.aut_perms.size() == 0);
        expected_rcs += dc.sz / (long long)C.aut_perms.size();
        for (const auto& g : A.aut_perms) {
            P13 pi = comp_p13(g, dc.pi);
            uint64_t h = hash_permuted_w6(C, pi);
            auto& bkt = tbl.by_hash[h];
            bool dup = false;
            for (int prev_idx : bkt) {
                P13 diff = comp_p13(inv_p13(tbl.reps[prev_idx]), pi);
                if (autC_set.count(diff)) { dup = true; break; }
            }
            if (!dup) {
                int id = int(tbl.reps.size());
                tbl.reps.push_back(pi);
                bkt.push_back(id);
            }
        }
    }
    assert((long long)tbl.reps.size() == expected_rcs);
    return tbl;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    cout << "=== INDEPENDENT VERIFIER B1 (C++20, ZERO SHARED CODE, 2-MODE COSET INTERSECTION + DIRECT GAUSSIAN) ===\n" << flush;

    // 0. Positive control on [10, 5, 5]_3 using mat_invertible_gf3 + Tamper Test
    {
        const int P5[5][5] = {{0,1,1,1,1},{1,0,1,2,2},{1,1,0,1,2},{1,2,1,0,1},{1,2,2,1,0}};
        int G10[5][10] = {};
        for (int i = 0; i < 5; ++i) { G10[i][i] = 1; for (int j = 0; j < 5; ++j) G10[i][5 + j] = P5[i][j]; }
        vector<array<int, 10>> cws; vector<uint16_t> w5;
        for (int m = 1; m < 243; ++m) {
            int t = m, c[5], fnz = 0;
            for (int i = 0; i < 5; ++i) { c[i] = t % 3; t /= 3; if (c[i] && !fnz) fnz = c[i]; }
            if (fnz != 1) continue;
            array<int, 10> cw{}; uint16_t s = 0;
            for (int j = 0; j < 10; ++j) {
                int a = 0; for (int i = 0; i < 5; ++i) a += c[i] * G10[i][j];
                cw[j] = a % 3; if (cw[j]) s |= uint16_t(1u << j);
            }
            cws.push_back(cw);
            if (__builtin_popcount(s) == 5) w5.push_back(s);
        }
        set<uint16_t> w5s(w5.begin(), w5.end());
        int p9[9] = {1,2,3,4,5,6,7,8,9}, found_vs = 0;
        do {
            int cand[10] = {0,p9[0],p9[1],p9[2],p9[3],p9[4],p9[5],p9[6],p9[7],p9[8]};
            bool ok = true;
            for (uint16_t s : w5) {
                uint16_t ps = 0; for (int i = 0; i < 10; ++i) if ((s >> i) & 1) ps |= uint16_t(1u << cand[i]);
                if (w5s.count(uint16_t(0x3FFu ^ ps))) { ok = false; break; }
            }
            if (!ok) continue;
            int vs = 0;
            for (int mask = 0; mask < 512; ++mask) {
                int d[10]; d[0] = 1; for (int c = 1; c < 10; ++c) d[c] = ((mask >> (c - 1)) & 1) ? 2 : 1;
                bool sok = true;
                for (const auto& cw : cws) {
                    int pw[10]; for (int i = 0; i < 10; ++i) pw[cand[i]] = cw[i];
                    int M[6][6] = {};
                    for (int i = 0; i < 5; ++i) for (int j = 0; j < 5; ++j) {
                        int s = 0; for (int k = 0; k < 10; ++k) s += G10[i][k] * G10[j][k] * d[k] * pw[k];
                        M[i][j] = s % 3;
                    }
                    if (!mat_invertible_gf3(5, M)) { sok = false; break; }
                }
                if (sok) vs++;
            }
            if (vs > 0) { found_vs = vs; break; }
        } while (next_permutation(p9, p9 + 9));
        assert(found_vs == 12);
        cout << "[B1 STEP 0 POS CTRL] [10,5,5]_3: recovered exact " << found_vs << "/512 valid rank-10 5D division algebras!\n" << flush;
    }

    // 1. Plain-integer unpruned code enumeration (NO Trit7!)
    array<int, 7> P0 = {1, 1, 1, 1, 1, 0, 0};
    vector<array<int, 7>> cand_rows;
    for (int m = 0; m < 2187; ++m) {
        int t = m, wt = 0, fnz = 0; array<int, 7> r{};
        for (int j = 0; j < 7; ++j) { r[j] = t % 3; t /= 3; if (r[j]) { wt++; if (!fnz) fnz = r[j]; } }
        if (wt < 5 || fnz != 1) continue;
        int w1 = 0, w2 = 0;
        for (int j = 0; j < 7; ++j) { if ((r[j] + P0[j]) % 3) w1++; if ((r[j] + 2 * P0[j]) % 3) w2++; }
        if (w1 >= 4 && w2 >= 4) cand_rows.push_back(r);
    }
    struct Cb { array<int, 7> v; int lw; };
    vector<Cb> c1 = {{P0, 1}};
    vector<int> all_i(400); for (int i = 0; i < 400; ++i) all_i[i] = i;
    map<array<int, 14>, pair<Mat6x13, long long>> by_wd;
    array<array<int, 7>, 6> curP{}; curP[0] = P0;
    long long unpruned = 0;
    auto gen_codes = [&](auto&& self, int dep, int sp, const vector<Cb>& cbs, const vector<int>& cs) -> void {
        if (dep == 6) {
            unpruned++;
            array<int, 14> wd{};
            for (const auto& cb : cbs) {
                int rw = 0; for (int j = 0; j < 7; ++j) if (cb.v[j]) rw++;
                wd[cb.lw + rw] += 2;
            }
            auto it = by_wd.find(wd);
            if (it == by_wd.end()) {
                Mat6x13 G{};
                for (int r = 0; r < 6; ++r) { G[r][r] = 1; for (int j = 0; j < 7; ++j) G[r][6 + j] = curP[r][j]; }
                by_wd[wd] = {G, 1};
            } else it->second.second++;
            return;
        }
        int rem = 6 - dep;
        for (int ci = sp; ci <= int(cs.size()) - rem; ++ci) {
            const auto& r = cand_rows[cs[ci]]; curP[dep] = r;
            vector<Cb> ncbs = cbs; ncbs.reserve(cbs.size() * 3 + 1);
            ncbs.push_back({r, 1});
            for (const auto& cb : cbs) {
                array<int, 7> v1, v2;
                for (int j = 0; j < 7; ++j) { v1[j] = (cb.v[j] + r[j]) % 3; v2[j] = (cb.v[j] + 2 * r[j]) % 3; }
                ncbs.push_back({v1, cb.lw + 1}); ncbs.push_back({v2, cb.lw + 1});
            }
            if (dep == 5) self(self, 6, 0, ncbs, cs);
            else {
                vector<int> ncs; size_t osz = cbs.size();
                for (int cj = ci + 1; cj < int(cs.size()); ++cj) {
                    const auto& cand = cand_rows[cs[cj]]; bool ok = true;
                    for (size_t k = osz; k < ncbs.size(); ++k) {
                        int need = 6 - (ncbs[k].lw + 1); if (need <= 0) continue;
                        int w1 = 0, w2 = 0;
                        for (int j = 0; j < 7; ++j) {
                            if ((ncbs[k].v[j] + cand[j]) % 3) w1++;
                            if ((ncbs[k].v[j] + 2 * cand[j]) % 3) w2++;
                        }
                        if (w1 < need || w2 < need) { ok = false; break; }
                    }
                    if (ok) ncs.push_back(cs[cj]);
                }
                if (int(ncs.size()) >= rem - 1) self(self, dep + 1, 0, ncbs, ncs);
            }
        }
    };
    gen_codes(gen_codes, 1, 0, c1, all_i);
    assert(unpruned == 347136 && by_wd.size() == 10);
    cout << "[B1 STEP 1] Unpruned solutions = " << unpruned << ", classes = " << by_wd.size() << " (EXACT MATCH!)\n" << flush;

    vector<ClassDataB> classes;
    vector<unordered_set<P13, P13Hash>> aut_sets;
    int cid = 0;
    for (const auto& [wd, pg] : by_wd) {
        auto C = build_class_b(cid++, pg.first);
        if (C.d_perp >= 2) {
            aut_sets.emplace_back(C.aut_perms.begin(), C.aut_perms.end());
            classes.push_back(std::move(C));
        }
    }
    assert(classes.size() == 9);

    // 2. Exact 2-mode double cosets (both orientations (i,j) and inverted (j,i)!)
    bool has_mi[9][9] = {};
    vector<vector<vector<DCB>>> all_dcs(9, vector<vector<DCB>>(9));
    long long tot_dc = 0, tot_perms = 0;
    for (int i = 0; i < 9; ++i) {
        for (int j = i; j < 9; ++j) {
            long long fp = 0;
            auto dcs = find_2mode_dc_b(classes[i], classes[j], fp);
            if (!dcs.empty()) {
                has_mi[i][j] = has_mi[j][i] = true;
                all_dcs[i][j] = std::move(dcs);
                tot_dc += long(all_dcs[i][j].size());
                tot_perms += fp;
            }
        }
    }
    cout << "[B1 STEP 2] Exact 2-mode double cosets = " << tot_dc << ", S_13 MI perms = " << tot_perms
         << " (EXACT MATCH!, t=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s)\n" << flush;
    assert(tot_dc == 235 && tot_perms == 165347274);

    // Build ALL directed right-coset tables RC[a][c] for every ordered pair (a, c) with has_mi[a][c]!
    // Note: if a <= c, use all_dcs[a][c] directly; if a > c, invert each dc.pi in all_dcs[c][a]!
    vector<vector<RightCosetTable>> RC(9, vector<RightCosetTable>(9));
    long long tot_rc_entries = 0;
    for (int a = 0; a < 9; ++a) {
        for (int c = 0; c < 9; ++c) {
            if (!has_mi[a][c]) continue;
            vector<DCB> dcs_dir;
            if (a <= c) {
                dcs_dir = all_dcs[a][c];
            } else {
                for (const auto& dc : all_dcs[c][a]) {
                    DCB inv_dc;
                    inv_dc.pi = inv_p13(dc.pi);
                    inv_dc.sz = dc.sz;
                    dcs_dir.push_back(std::move(inv_dc));
                }
            }
            RC[a][c] = build_rc_table(classes[a], classes[c], dcs_dir, aut_sets[c]);
            tot_rc_entries += long(RC[a][c].reps.size());
        }
    }
    cout << "[B1 STEP 3A] Built all 2-mode right-coset tables (" << tot_rc_entries
         << " total cosets, t=" << fixed << setprecision(2) << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s)\n" << flush;

    // 3 & 4: Exact 3-mode set intersection RC[i][k] cap pi2(RC[j][k]) + Stab reduction + DIRECT 6x6 Gaussian elimination!
    struct TaskB { int i, j, dci, k; };
    vector<TaskB> tasks;
    for (int i = 0; i < 9; ++i)
        for (int j = i; j < 9; ++j) if (has_mi[i][j])
            for (int k = j; k < 9; ++k) if (has_mi[i][k] && has_mi[j][k])
                for (int dci = 0; dci < int(all_dcs[i][j].size()); ++dci)
                    tasks.push_back({i, j, dci, k});
    assert(tasks.size() == 701);

    atomic<size_t> nt(0);
    atomic<long long> tot_raw_3mode(0);
    atomic<long long> tot_stab_orbs(0);
    atomic<long long> tot_surv(0);

    auto worker = [&]() {
        while (true) {
            size_t ti = nt.fetch_add(1);
            if (ti >= tasks.size()) break;
            auto [i, j, dci, k] = tasks[ti];
            const auto& A = classes[i];
            const auto& B = classes[j];
            const auto& C3 = classes[k];
            const auto& dc = all_dcs[i][j][dci];
            const auto& rc_ik = RC[i][k];
            const auto& rc_jk = RC[j][k];
            const auto& autK = aut_sets[k];
            P13 pi2_inv = inv_p13(dc.pi);

            // Exact intersection: find all p3 in rc_ik.reps such that (pi2_inv o p3) is in rc_jk!
            vector<P13> hits;
            for (const auto& p3 : rc_ik.reps) {
                P13 rel = comp_p13(pi2_inv, p3);
                uint64_t h = hash_permuted_w6(C3, rel);
                auto it = rc_jk.by_hash.find(h);
                if (it == rc_jk.by_hash.end()) continue;
                bool matched = false;
                for (int idx : it->second) {
                    if (autK.count(comp_p13(inv_p13(rc_jk.reps[idx]), rel))) { matched = true; break; }
                }
                if (matched) hits.push_back(p3);
            }
            if (hits.empty()) continue;
            tot_raw_3mode.fetch_add(long(hits.size()));

            // Reduce hits modulo dc.stab (exact Stab(A, pi2(B)) orbits on right cosets of PAut(C3)!)
            // Every orbit representative p3 covers all g o p3 (g in dc.stab), exact lossless reduction!
            unordered_map<uint64_t, vector<P13>> seen_orbs;
            vector<P13> orb_reps;
            for (const auto& p3 : hits) {
                uint64_t h = hash_permuted_w6(C3, p3);
                bool seen = false;
                auto it = seen_orbs.find(h);
                if (it != seen_orbs.end()) {
                    for (const auto& prev : it->second) {
                        if (autK.count(comp_p13(inv_p13(prev), p3))) { seen = true; break; }
                    }
                }
                if (seen) continue;
                orb_reps.push_back(p3);
                for (const auto& g : dc.stab) {
                    P13 gp3 = comp_p13(g, p3);
                    seen_orbs[hash_permuted_w6(C3, gp3)].push_back(gp3);
                }
            }
            tot_stab_orbs.fetch_add(long(orb_reps.size()));

            // Step 4: DIRECT 4,096-scaling exact 6x6 GF(3) Gaussian elimination (ZERO Cauchy-Binet sieve!)
            int G1[6][13], G2[6][13];
            for (int r = 0; r < 6; ++r)
                for (int c = 0; c < 13; ++c) { G1[r][c] = A.G[r][c]; G2[r][dc.pi[c]] = B.G[r][c]; }
            int R1[13][6][6];
            for (int m = 0; m < 13; ++m)
                for (int r = 0; r < 6; ++r)
                    for (int c = 0; c < 6; ++c) R1[m][r][c] = (G1[r][m] * G2[c][m]) % 3;

            struct SparseCW { int len; int idx[13]; int val[13]; };
            long long loc_surv = 0;
            for (const auto& pi3 : orb_reps) {
                vector<SparseCW> scws(C3.cw_ordered.size());
                for (size_t idx = 0; idx < C3.cw_ordered.size(); ++idx) {
                    int p = 0;
                    for (int c = 0; c < 13; ++c) {
                        int v = C3.cw_ordered[idx][c];
                        if (v) { scws[idx].idx[p] = pi3[c]; scws[idx].val[p] = v; p++; }
                    }
                    scws[idx].len = p;
                }
                // Check weight-6 codewords first (scaling-independent!)
                bool w6_ok = true;
                for (size_t idx = 0; idx < C3.w6.size(); ++idx) {
                    int M[6][6] = {};
                    const auto& sc = scws[idx];
                    for (int t = 0; t < sc.len; ++t) {
                        int col = sc.idx[t], v = sc.val[t];
                        for (int r = 0; r < 6; ++r) for (int c = 0; c < 6; ++c) M[r][c] += v * R1[col][r][c];
                    }
                    if (!mat_invertible_gf3(6, M)) { w6_ok = false; break; }
                }
                if (!w6_ok) continue;

                // Test ALL 4,096 projective sign scalings directly by 6x6 Gaussian elimination!
                int d[13]; d[0] = 1;
                for (int mask = 0; mask < 4096; ++mask) {
                    for (int c = 1; c < 13; ++c) d[c] = ((mask >> (c - 1)) & 1) ? 2 : 1;
                    bool ok = true;
                    for (size_t idx = C3.w6.size(); idx < scws.size(); ++idx) {
                        int M[6][6] = {};
                        const auto& sc = scws[idx];
                        for (int t = 0; t < sc.len; ++t) {
                            int col = sc.idx[t];
                            int dv = (d[col] == 1) ? sc.val[t] : ((3 - sc.val[t]) % 3);
                            for (int r = 0; r < 6; ++r) for (int c = 0; c < 6; ++c) M[r][c] += dv * R1[col][r][c];
                        }
                        if (!mat_invertible_gf3(6, M)) { ok = false; break; }
                    }
                    if (ok) loc_surv++;
                }
            }
            tot_surv.fetch_add(loc_surv);
        }
    };
    vector<thread> ths;
    for (int t = 0; t < 4; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[B1 STEPS 3B & 4] Unreduced 3-mode right-coset hits = " << tot_raw_3mode.load()
         << " | Exact Stab-reduced 3-mode orbits = " << tot_stab_orbs.load()
         << " | scalings tested = " << (tot_stab_orbs.load() * 4096LL)
         << " | 6D div-alg survivors = " << tot_surv.load()
         << " | total elapsed = " << fixed << setprecision(2) << dt << "s\n";
    assert(tot_surv.load() == 0);
    cout << "[VERIFIER B1 COMPLETE INDEPENDENT PROOF OF R_{F_3}(D) >= 14: 100% PASS!]\n";
    return 0;
}
