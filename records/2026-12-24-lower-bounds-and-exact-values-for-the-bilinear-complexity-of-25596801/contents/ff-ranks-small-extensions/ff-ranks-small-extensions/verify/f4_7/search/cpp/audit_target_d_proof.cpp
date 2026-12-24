// [package copy] Edited for the publication bundle (otherwise identical to the search original):
//   * hard-coded absolute input/output paths replaced by pkg_in(name) / pkg_out(name), which resolve to
//     $F47_DATA/name (default ../../data/f4_7/search) and $F47_OUT/name (default build), relative to verify/f4_7;
//   * thread counts read from env JOBS (default as in the original, 4).

#include <cstdlib>
#include <string>
inline std::string pkg_in(const char* n){ const char* e=std::getenv("F47_DATA"); return std::string(e&&*e?e:"../../data/f4_7/search")+"/"+n; }
inline std::string pkg_out(const char* n){ const char* e=std::getenv("F47_OUT"); return std::string(e&&*e?e:"build")+"/"+n; }
inline int pkg_jobs(int def){ const char* e=std::getenv("JOBS"); int j=e?std::atoi(e):0; return j>0?j:def; }
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using namespace std;

static constexpr uint8_t GF4_MUL[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t GF4_INV[4] = {0, 1, 3, 2};
static constexpr uint8_t GF4_FROB[4] = {0, 1, 3, 2};
using Mat = vector<vector<uint8_t>>;

static Mat rref(Mat A) {
    int m = static_cast<int>(A.size()), n = static_cast<int>(A[0].size()), r = 0;
    for (int c = 0; c < n && r < m; ++c) {
        int piv = -1;
        for (int i = r; i < m; ++i) if (A[i][c]) { piv = i; break; }
        if (piv == -1) continue;
        swap(A[r], A[piv]);
        uint8_t inv = GF4_INV[A[r][c]];
        for (int j = c; j < n; ++j) A[r][j] = GF4_MUL[A[r][j]][inv];
        for (int i = 0; i < m; ++i)
            if (i != r && A[i][c]) {
                uint8_t f = A[i][c];
                for (int j = c; j < n; ++j) A[i][j] ^= GF4_MUL[f][A[r][j]];
            }
        ++r;
    }
    return A;
}

static Mat gf4_dual(Mat G) {
    G = rref(std::move(G));
    int k = static_cast<int>(G.size()), n = static_cast<int>(G[0].size());
    vector<int> piv_cols; vector<bool> is_piv(n, false);
    for (int i = 0; i < k; ++i)
        for (int c = 0; c < n; ++c)
            if (G[i][c]) { piv_cols.push_back(c); is_piv[c] = true; break; }
    vector<int> free_cols;
    for (int c = 0; c < n; ++c) if (!is_piv[c]) free_cols.push_back(c);
    Mat H(n - k, vector<uint8_t>(n, 0));
    for (int i = 0; i < n - k; ++i) {
        int fc = free_cols[i]; H[i][fc] = 1;
        for (int j = 0; j < k; ++j) H[i][piv_cols[j]] = G[j][fc];
    }
    return H;
}

static Mat permute_cols(const Mat& G, const array<int, 15>& p) {
    Mat R(G.size(), vector<uint8_t>(15, 0));
    for (size_t i = 0; i < G.size(); ++i)
        for (int j = 0; j < 15; ++j) R[i][p[j]] = G[i][j];
    return R;
}

static Mat frob_mat(Mat G) {
    for (auto& r : G) for (auto& x : r) x = GF4_FROB[x];
    return G;
}

static array<int, 15> compose(const array<int, 15>& f, const array<int, 15>& g) {
    array<int, 15> r{}; for (int i = 0; i < 15; ++i) r[i] = f[g[i]]; return r;
}
static array<int, 15> invert_perm(const array<int, 15>& p) {
    array<int, 15> inv{}; for (int i = 0; i < 15; ++i) inv[p[i]] = i; return inv;
}
static inline uint32_t apply_perm_mask(uint32_t m, const array<int, 15>& p) {
    uint32_t r = 0; while (m) { int b = __builtin_ctz(m); r |= (1u << p[b]); m &= m - 1; } return r;
}

struct SuppClass { vector<uint32_t> S7, S8, S6d; vector<array<int, 15>> aut; };

static vector<SuppClass> load_and_auts(const string& path) {
    ifstream in(path);
    vector<SuppClass> res;
    string line;
    while (getline(in, line)) {
        istringstream iss(line); string tag; iss >> tag;
        if (tag == "CLASS") res.emplace_back();
        else if (tag == "S7" || tag == "S8" || tag == "S6D") {
            int n; iss >> n; vector<uint32_t> v(n);
            for (int i = 0; i < n; ++i) iss >> v[i];
            if (tag == "S7") res.back().S7 = std::move(v);
            else if (tag == "S8") res.back().S8 = std::move(v);
            else res.back().S6d = std::move(v);
        }
    }
    for (auto& C : res) {
        vector<uint8_t> in7(32768, 0), in8(32768, 0), in6(32768, 0);
        for (uint32_t m : C.S7) in7[m] = 1;
        for (uint32_t m : C.S8) in8[m] = 1;
        for (uint32_t m : C.S6d) in6[m] = 1;
        uint8_t p7[15][15]{}, p6[15][15]{}, t7[15][15][15]{}, t6[15][15][15]{};
        array<int, 15> d7{}, d6{};
        for (uint32_t m : C.S7) for (int i = 0; i < 15; ++i) if (m & (1u << i)) d7[i]++;
        for (uint32_t m : C.S6d) for (int i = 0; i < 15; ++i) if (m & (1u << i)) d6[i]++;
        for (int i = 0; i < 15; ++i) for (int j = 0; j < 15; ++j) {
            uint32_t m = (1u << i) | (1u << j);
            for (uint32_t b : C.S7) if ((b & m) == m) p7[i][j]++;
            for (uint32_t b : C.S6d) if ((b & m) == m) p6[i][j]++;
        }
        for (int i = 0; i < 15; ++i) for (int j = i + 1; j < 15; ++j) for (int l = j + 1; l < 15; ++l) {
            uint32_t m = (1u << i) | (1u << j) | (1u << l);
            uint8_t c7 = 0, c6 = 0;
            for (uint32_t b : C.S7) if ((b & m) == m) c7++;
            for (uint32_t b : C.S6d) if ((b & m) == m) c6++;
            t7[i][j][l] = t7[i][l][j] = t7[j][i][l] = t7[j][l][i] = t7[l][i][j] = t7[l][j][i] = c7;
            t6[i][j][l] = t6[i][l][j] = t6[j][i][l] = t6[j][l][i] = t6[l][i][j] = t6[l][j][i] = c6;
        }
        auto vtx_sig = [&](int v) {
            vector<int> sig = {d7[v], d6[v]};
            vector<int> a, b, ta, tb;
            for (int j = 0; j < 15; ++j) if (j != v) { a.push_back(p7[v][j]); b.push_back(p6[v][j]); }
            sort(a.begin(), a.end()); sort(b.begin(), b.end());
            sig.insert(sig.end(), a.begin(), a.end()); sig.insert(sig.end(), b.begin(), b.end());
            for (int j = 0; j < 15; ++j) if (j != v)
                for (int l = j + 1; l < 15; ++l) if (l != v) { ta.push_back(t7[v][j][l]); tb.push_back(t6[v][j][l]); }
            sort(ta.begin(), ta.end()); sort(tb.begin(), tb.end());
            sig.insert(sig.end(), ta.begin(), ta.end()); sig.insert(sig.end(), tb.begin(), tb.end());
            return sig;
        };
        vector<vector<int>> sig(15), cands(15);
        for (int i = 0; i < 15; ++i) sig[i] = vtx_sig(i);
        for (int i = 0; i < 15; ++i) for (int j = 0; j < 15; ++j) if (sig[i] == sig[j]) cands[i].push_back(j);
        array<int, 15> p{}; p.fill(-1); bool used[15]{};
        auto dfs = [&](auto&& self, int u) -> void {
            if (u == 15) {
                for (uint32_t m : C.S6d) if (!in6[apply_perm_mask(m, p)]) return;
                for (uint32_t m : C.S7) if (!in7[apply_perm_mask(m, p)]) return;
                for (uint32_t m : C.S8) if (!in8[apply_perm_mask(m, p)]) return;
                C.aut.push_back(p); return;
            }
            for (int v : cands[u]) {
                if (used[v]) continue;
                bool ok = true;
                for (int a = 0; a < u && ok; ++a) {
                    if (p7[u][a] != p7[v][p[a]] || p6[u][a] != p6[v][p[a]]) { ok = false; break; }
                    for (int b = a + 1; b < u; ++b)
                        if (t7[u][a][b] != t7[v][p[a]][p[b]] || t6[u][a][b] != t6[v][p[a]][p[b]]) { ok = false; break; }
                }
                if (!ok) continue;
                p[u] = v; used[v] = true; self(self, u + 1); used[v] = false; p[u] = -1;
            }
        };
        dfs(dfs, 0);
    }
    return res;
}

static uint64_t enum_no_bad6(const SuppClass& A, const SuppClass& B, int num_threads) {
    vector<uint8_t> bad7(32768, 0), bad8(32768, 0);
    for (uint32_t a : A.S7) bad8[(~a) & 0x7FFFu] = 1;
    for (uint32_t m = 0; m < 32768; ++m) {
        if (__builtin_popcount(m) == 7) {
            bool b = false;
            for (uint32_t a : A.S7) if ((a & m) == 0) { b = true; break; }
            if (!b) for (uint32_t a : A.S8) if ((a & m) == 0) { b = true; break; }
            if (b) bad7[m] = 1;
        }
    }
    // Order purely by S7/S8 (completely independent of S6d.)
    vector<int> order;
    uint32_t placed = 0;
    for (int i = 0; i < 15; ++i)
        if (B.S7[0] & (1u << i)) { order.push_back(i); placed |= (1u << i); }
    while (order.size() < 15) {
        int bv = -1, bs = -1;
        for (int v = 0; v < 15; ++v) {
            if (placed & (1u << v)) continue;
            uint32_t nm = placed | (1u << v);
            int sc = 0;
            for (uint32_t s : B.S7) if ((s & nm) == s && (s & (1u << v))) sc += 5;
            for (uint32_t s : B.S8) if ((s & nm) == s && (s & (1u << v))) sc += 2;
            if (sc > bs) { bs = sc; bv = v; }
        }
        order.push_back(bv); placed |= (1u << bv);
    }
    vector<vector<array<int, 7>>> chk7(15);
    vector<vector<array<int, 8>>> chk8(15);
    int pos[15]; for (int d = 0; d < 15; ++d) pos[order[d]] = d;
    for (uint32_t s : B.S7) {
        array<int, 7> vs{}; int k = 0, mx = 0;
        for (int i = 0; i < 15; ++i) if (s & (1u << i)) { vs[k++] = i; mx = max(mx, pos[i]); }
        chk7[mx].push_back(vs);
    }
    for (uint32_t s : B.S8) {
        array<int, 8> vs{}; int k = 0, mx = 0;
        for (int i = 0; i < 15; ++i) if (s & (1u << i)) { vs[k++] = i; mx = max(mx, pos[i]); }
        chk8[mx].push_back(vs);
    }
    struct Job { int j0, j1, j2; uint64_t osz; };
    vector<Job> jobs;
    vector<uint8_t> vis(15 * 15 * 15, 0);
    for (int j0 = 0; j0 < 15; ++j0)
        for (int j1 = 0; j1 < 15; ++j1) if (j1 != j0)
            for (int j2 = 0; j2 < 15; ++j2) if (j2 != j0 && j2 != j1) {
                int code = (j0 * 15 + j1) * 15 + j2;
                if (vis[code]) continue;
                uint64_t osz = 0;
                for (const auto& g : A.aut) {
                    int c = (g[j0] * 15 + g[j1]) * 15 + g[j2];
                    if (!vis[c]) { vis[c] = 1; osz++; }
                }
                jobs.push_back({j0, j1, j2, osz});
            }
    atomic<size_t> nj{0};
    atomic<uint64_t> tot_mi{0};
    auto worker = [&]() {
        uint64_t loc = 0;
        while (true) {
            size_t ji = nj.fetch_add(1);
            if (ji >= jobs.size()) break;
            const auto& jb = jobs[ji];
            array<int, 15> p{};
            p[order[0]] = jb.j0; p[order[1]] = jb.j1; p[order[2]] = jb.j2;
            uint32_t used = (1u << jb.j0) | (1u << jb.j1) | (1u << jb.j2);
            uint64_t jmi = 0;
            auto dfs = [&](auto&& self, int d) -> void {
                if (d == 15) { jmi++; return; }
                int v = order[d];
                for (int j = 0; j < 15; ++j) {
                    if (used & (1u << j)) continue;
                    p[v] = j;
                    bool ok = true;
                    for (const auto& s : chk7[d]) {
                        uint32_t m = (1u << p[s[0]]) | (1u << p[s[1]]) | (1u << p[s[2]]) |
                                     (1u << p[s[3]]) | (1u << p[s[4]]) | (1u << p[s[5]]) | (1u << p[s[6]]);
                        if (bad7[m]) { ok = false; break; }
                    }
                    if (ok) {
                        for (const auto& s : chk8[d]) {
                            uint32_t m = (1u << p[s[0]]) | (1u << p[s[1]]) | (1u << p[s[2]]) |
                                         (1u << p[s[3]]) | (1u << p[s[4]]) | (1u << p[s[5]]) |
                                         (1u << p[s[6]]) | (1u << p[s[7]]);
                            if (bad8[m]) { ok = false; break; }
                        }
                    }
                    if (ok) { used |= (1u << j); self(self, d + 1); used ^= (1u << j); }
                }
            };
            dfs(dfs, 3);
            loc += jmi * jb.osz;
        }
        tot_mi.fetch_add(loc);
    };
    vector<thread> pool;
    for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();
    return tot_mi.load();
}

int main() {
    auto classes = load_and_auts(pkg_in("classes_15_7_7.txt"));

    // 1. Check where p2_lahc lies inside M_1's 2 orbits.
    array<int, 15> p2_lahc = {1,12,5,11,13,8,10,0,7,2,9,4,14,6,3};
    array<int, 15> m1_orb0 = {0,2,1,8,12,6,14,5,9,10,11,7,13,3,4};
    array<int, 15> m1_orb1 = {0,3,4,1,11,12,10,9,2,6,7,8,13,14,5};
    auto in_orb = [&](const array<int, 15>& target, const array<int, 15>& rep) {
        for (const auto& g : classes[1].aut)
            for (const auto& h : classes[1].aut) {
                if (compose(g, compose(rep, h)) == target) return true;
                if (compose(g, compose(invert_perm(rep), h)) == target) return true;
            }
        return false;
    };
    cout << "Audit 1: LAHC witness p2_lahc in M_1 Orbit #0 (0 3-mode triples)? "
         << (in_orb(p2_lahc, m1_orb0) ? "YES" : "NO")
         << " | in Orbit #1? " << (in_orb(p2_lahc, m1_orb1) ? "YES" : "NO") << "\n";

    // 2. Cross-check (M_3, M_3) and (M_1, M_1) WITHOUT bad6 pruning (pure bad7+bad8 only.)
    auto t0 = chrono::steady_clock::now();
    uint64_t mi_33 = enum_no_bad6(classes[3], classes[3], pkg_jobs(4));
    auto t1 = chrono::steady_clock::now();
    uint64_t mi_11 = enum_no_bad6(classes[1], classes[1], pkg_jobs(4));
    auto t2 = chrono::steady_clock::now();
    cout << "Audit 2 (NO-bad6 pure S7+S8 cross-check):\n";
    cout << "  (M_3, M_3): total_MI_in_S15 = " << mi_33 << " (expected 0) ["
         << chrono::duration_cast<chrono::milliseconds>(t1 - t0).count() << " ms]\n";
    cout << "  (M_1, M_1): total_MI_in_S15 = " << mi_11 << " (expected 7920) ["
         << chrono::duration_cast<chrono::milliseconds>(t2 - t1).count() << " ms]\n";
    if (mi_33 != 0 || mi_11 != 7920) { cerr << "AUDIT 2 FAILED.\n"; return 1; }

    // 3. Test whether WEIGHT-6 DUAL COLLISIONS ALONE (without weight 7!) kill 100% of all 32 triples.
    vector<Mat> Gs = {
        { // M_0
            {1,0,0,0,0,0,0,1,2,1,1,1,1,0,0},
            {0,1,0,0,0,0,0,1,1,2,1,0,2,1,0},
            {0,0,1,0,0,0,0,1,2,3,1,2,0,2,1},
            {0,0,0,1,0,0,0,1,0,1,2,0,1,2,1},
            {0,0,0,0,1,0,0,1,3,2,0,1,1,1,2},
            {0,0,0,0,0,1,0,0,1,0,1,1,1,1,1},
            {0,0,0,0,0,0,1,0,0,1,1,1,2,2,3}
        },
        { // M_1
            {1,0,0,0,0,0,0,1,2,2,1,1,1,0,0},
            {0,1,0,0,0,0,0,1,3,1,2,1,0,2,0},
            {0,0,1,0,0,0,0,1,0,2,1,3,2,1,1},
            {0,0,0,1,0,0,0,1,1,3,3,1,0,0,2},
            {0,0,0,0,1,0,0,1,3,1,3,0,3,1,2},
            {0,0,0,0,0,1,0,0,1,0,1,1,1,1,1},
            {0,0,0,0,0,0,1,0,0,1,1,1,2,2,3}
        }
    };
    // Quick check on M_0 orb 0 and M_1 orb 1 with wt-6 ONLY.
    // Reuse exact bit-sliced wt-6 sieve on all 32 triples.
    ifstream in(pkg_in("mi_pair_orbits_15_7_7.txt"));
    map<pair<int, int>, vector<array<int, 15>>> reps;
    string tag;
    while (in >> tag) {
        if (tag == "PAIR") {
            int ia, ib; size_t cnt; uint64_t tot; in >> ia >> ib >> cnt >> tot;
            for (size_t k = 0; k < cnt; ++k) {
                array<int, 15> p{}; for (int i = 0; i < 15; ++i) in >> p[i];
                reps[{ia, ib}].push_back(p);
            }
        }
    }
    // Check wt-6 ONLY sieve across all 32 triples
    uint64_t pow3[16]; pow3[0] = 1; for (int i = 1; i <= 15; ++i) pow3[i] = pow3[i - 1] * 3ULL;
    auto gen_cw = [](const Mat& M, int max_w) {
        int k = static_cast<int>(M.size());
        vector<uint32_t> rlo(k, 0), rhi(k, 0);
        for (int i = 0; i < k; ++i) for (int j = 0; j < 15; ++j) {
            if (M[i][j] & 1) rlo[i] |= (1u << j);
            if (M[i][j] & 2) rhi[i] |= (1u << j);
        }
        vector<uint32_t> clo = {0}, chi = {0};
        for (int i = 0; i < k; ++i) {
            size_t sz = clo.size();
            uint32_t slo[4] = {0, rlo[i], rhi[i], rlo[i] ^ rhi[i]};
            uint32_t shi[4] = {0, rhi[i], rlo[i] ^ rhi[i], rlo[i]};
            for (int s = 1; s <= 3; ++s)
                for (size_t idx = 0; idx < sz; ++idx) {
                    clo.push_back(clo[idx] ^ slo[s]);
                    chi.push_back(chi[idx] ^ shi[s]);
                }
        }
        vector<tuple<uint32_t, uint32_t, uint32_t>> res;
        for (size_t idx = 1; idx < clo.size(); ++idx) {
            uint32_t m = clo[idx] | chi[idx];
            if (__builtin_popcount(m) > max_w) continue;
            int lb = __builtin_ctz(m);
            uint8_t v = static_cast<uint8_t>(((clo[idx] >> lb) & 1u) | (((chi[idx] >> lb) & 1u) << 1));
            if (v == 1) res.push_back({m, clo[idx], chi[idx]});
        }
        return res;
    };
    int wt6_full_kills = 0, total_triples = 0;
    uint64_t max_rem_wt6 = 0;
    for (int ci : {0, 1}) {
        const auto& C = classes[ci];
        set<array<int, 15>> all_mi;
        for (const auto& r : reps[{ci, ci}])
            for (const auto& g : C.aut) for (const auto& h : C.aut) {
                all_mi.insert(compose(g, compose(r, h)));
                all_mi.insert(compose(g, compose(invert_perm(r), h)));
            }
        for (size_t oi = 0; oi < reps[{ci, ci}].size(); ++oi) {
            const auto& p2 = reps[{ci, ci}][oi];
            auto p2_inv = invert_perm(p2);
            set<array<int, 15>> p3_cosets;
            for (const auto& p3 : all_mi) if (all_mi.count(compose(p2_inv, p3))) {
                array<int, 15> canon = p3;
                for (const auto& h : C.aut) { auto q = compose(p3, h); if (q < canon) canon = q; }
                p3_cosets.insert(canon);
            }
            for (const auto& p3 : p3_cosets) {
                for (int f2 = 0; f2 < 2; ++f2) for (int f3 = 0; f3 < 2; ++f3) {
                    total_triples++;
                    Mat G1 = Gs[ci], G2 = permute_cols(f2 ? frob_mat(G1) : G1, p2);
                    Mat G3 = permute_cols(f3 ? frob_mat(G1) : G1, p3);
                    Mat H3 = gf4_dual(G3);
                    auto h6 = gen_cw(H3, 6);
                    vector<pair<uint32_t, uint32_t>> h6_map(32768, {0, 0});
                    vector<uint8_t> has6(32768, 0);
                    for (auto [m, lo, hi] : h6) { has6[m] = 1; h6_map[m] = {lo, hi}; }
                    auto c1 = gen_cw(G1, 15), c2 = gen_cw(G2, 15);
                    vector<uint8_t> alive(pow3[14], 1);
                    uint64_t rem = pow3[14];
                    set<tuple<uint32_t, uint32_t, uint32_t>> seen;
                    for (auto [m1, lo1, hi1] : c1) {
                        if (rem == 0) break;
                        for (auto [m2, lo2, hi2] : c2) {
                            uint32_t s = m1 & m2;
                            if (!has6[s]) continue;
                            uint32_t hh = hi1 & hi2;
                            uint32_t zlo = (lo1 & lo2) ^ hh;
                            uint32_t zhi = (lo1 & hi2) ^ (hi1 & lo2) ^ hh;
                            int lb = __builtin_ctz(s);
                            uint8_t v0 = static_cast<uint8_t>(((zlo >> lb) & 1u) | (((zhi >> lb) & 1u) << 1));
                            if (v0 == 2) { uint32_t t = zlo; zlo = t ^ zhi; zhi = t; }
                            else if (v0 == 3) { uint32_t t = zlo; zlo = zhi; zhi = t ^ zhi; }
                            if (!seen.insert({s, zlo, zhi}).second) continue;
                            auto [hlo, hhi] = h6_map[s];
                            int coords[6], nc = 0, free_c[15], nf = 0; uint8_t req[6];
                            bool has0 = (s & 1u) != 0;
                            for (int j = 0; j < 15; ++j) {
                                if (s & (1u << j)) {
                                    uint8_t zv = static_cast<uint8_t>(((zlo >> j) & 1u) | (((zhi >> j) & 1u) << 1));
                                    uint8_t hv = static_cast<uint8_t>(((hlo >> j) & 1u) | (((hhi >> j) & 1u) << 1));
                                    coords[nc] = j; req[nc] = GF4_MUL[hv][GF4_INV[zv]]; nc++;
                                } else if (j > 0) free_c[nf++] = j;
                            }
                            uint8_t lams[3]; int nl = has0 ? 1 : 3;
                            if (has0) lams[0] = GF4_INV[req[0]]; else { lams[0]=1; lams[1]=2; lams[2]=3; }
                            uint64_t fs[15]; for (int i = 0; i < nf; ++i) fs[i] = pow3[free_c[i] - 1];
                            for (int li = 0; li < nl; ++li) {
                                uint64_t base = 0;
                                for (int i = 0; i < nc; ++i) if (coords[i] > 0)
                                    base += static_cast<uint64_t>(GF4_MUL[lams[li]][req[i]] - 1) * pow3[coords[i] - 1];
                                uint8_t dig[15]{}; uint64_t cur = base, tot = pow3[nf];
                                for (uint64_t st = 0; st < tot; ++st) {
                                    if (alive[cur]) { alive[cur] = 0; rem--; }
                                    for (int i = 0; i < nf; ++i) {
                                        if (dig[i] < 2) { dig[i]++; cur += fs[i]; break; }
                                        else { dig[i] = 0; cur -= 2 * fs[i]; }
                                    }
                                }
                            }
                            if (rem == 0) break;
                        }
                    }
                    if (rem == 0) wt6_full_kills++;
                    if (rem > max_rem_wt6) max_rem_wt6 = rem;
                }
            }
        }
    }
    cout << "Audit 3 (WEIGHT-6 DUAL COLLISIONS ALONE.): " << wt6_full_kills << " / " << total_triples
         << " triples 100% killed by weight-6 dual codewords alone (max remaining = " << max_rem_wt6 << ").\n";
    return 0;
}
