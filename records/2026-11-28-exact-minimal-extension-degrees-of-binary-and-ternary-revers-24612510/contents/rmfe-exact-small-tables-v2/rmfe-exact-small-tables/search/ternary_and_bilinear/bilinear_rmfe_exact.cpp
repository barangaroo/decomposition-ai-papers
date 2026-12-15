#include <iostream>
#include <vector>
#include <cstdint>
#include <cstring>
#include <cassert>
#include <chrono>
#include <iomanip>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
using namespace std;

// Exact GF(2^m) arithmetic for m <= 16
struct GF2m {
    int m;
    uint32_t N;
    uint32_t poly;
    vector<uint16_t> exp_tab;
    vector<uint16_t> log_tab;

    static uint32_t default_poly(int m) {
        switch (m) {
            case 3:  return 0b1011;
            case 4:  return 0b10011;
            case 5:  return 0b100101;
            case 6:  return 0b1000011;
            case 7:  return 0b10000011;
            case 8:  return 0b100011011;
            case 9:  return 0b1000010001;
            case 10: return 0b10000001001;
            case 12: return 0b1000001010011;
            default: throw runtime_error("unsupported m");
        }
    }

    uint16_t mul_slow(uint16_t a, uint16_t b) const {
        uint32_t res = 0, aa = a;
        while (b) {
            if (b & 1) res ^= aa;
            aa <<= 1;
            if (aa & N) aa ^= poly;
            b >>= 1;
        }
        return (uint16_t)res;
    }

    GF2m(int m_, uint32_t poly_ = 0) : m(m_), N(1u << m_), poly(poly_ ? poly_ : default_poly(m_)) {
        exp_tab.resize(2 * N);
        log_tab.assign(N, 0);
        uint16_t g = 2;
        for (; g < N; g++) {
            uint16_t x = 1;
            bool ok = true;
            for (uint32_t i = 1; i < N - 1; i++) {
                x = mul_slow(x, g);
                if (x == 1) { ok = false; break; }
            }
            if (ok) break;
        }
        uint16_t x = 1;
        for (uint32_t i = 0; i < N - 1; i++) {
            exp_tab[i] = x;
            exp_tab[i + N - 1] = x;
            log_tab[x] = (uint16_t)i;
            x = mul_slow(x, g);
        }
    }

    inline uint16_t mul(uint16_t a, uint16_t b) const {
        if (!a || !b) return 0;
        return exp_tab[log_tab[a] + log_tab[b]];
    }
};

struct Basis {
    uint16_t b[16];
    int dim;
    Basis() : dim(0) { memset(b, 0, sizeof(b)); }
    inline bool insert(uint16_t x) {
        while (x) {
            int msb = 31 - __builtin_clz((uint32_t)x);
            if (!b[msb]) { b[msb] = x; dim++; return true; }
            x ^= b[msb];
        }
        return false;
    }
    inline bool contains(uint16_t x) const {
        while (x) {
            int msb = 31 - __builtin_clz((uint32_t)x);
            if (!b[msb]) return false;
            x ^= b[msb];
        }
        return true;
    }
};

// Exhaustive exact check for bilinear (k, 2k-1)_2 RMFE by enumerating ALL
// (k-1)-dimensional subspaces V subset GF(2^m) with 1 not in V.
// Proof of completeness:
//   WLOG u_0 = v_0 = 1. Then u_1..u_{k-1} in V (lin indep) => dim(V) >= k-1.
//   Also dim(V) <= m - k = k - 1 => dim(V) = k - 1, and 1 not in V.
//   Both {u_1..u_{k-1}} and {v_1..v_{k-1}} must be bases of V, with
//   u_i * v_j in V for all i != j, and {1, u_1 v_1, ..., u_{k-1} v_{k-1}}
//   linearly independent modulo V.
struct BilinearTightSolver {
    GF2m F;
    int k, m, d; // d = k - 1
    atomic<bool> found{false};
    vector<uint16_t> sol_u, sol_v;
    mutex mtx;
    atomic<uint64_t> subspaces_checked{0};
    atomic<uint64_t> graph_survivors{0};

    BilinearTightSolver(int k_, int m_, uint32_t poly_ = 0)
        : F(m_, poly_), k(k_), m(m_), d(k_ - 1) {
        assert(m == 2 * k - 1);
    }

    bool check_subspace(const uint16_t* basis_vecs) {
        // Generate all 2^d - 1 nonzero elements of V
        const int sz = (1 << d) - 1;
        uint16_t elems[32];
        elems[0] = 0;
        int cnt = 1;
        for (int i = 0; i < d; i++) {
            uint16_t v = basis_vecs[i];
            for (int j = 0; j < cnt; j++) elems[cnt + j] = elems[j] ^ v;
            cnt <<= 1;
        }
        // Shift out 0: elems[0..sz-1] are nonzero elements of V
        for (int i = 0; i < sz; i++) elems[i] = elems[i + 1];

        // Bitmask of V (m <= 10 => N <= 1024 => 16 uint64_t)
        uint64_t in_V[16];
        int words = (F.N + 63) / 64;
        memset(in_V, 0, words * sizeof(uint64_t));
        in_V[0] |= 1ULL; // 0 in V
        for (int i = 0; i < sz; i++) {
            in_V[elems[i] >> 6] |= (1ULL << (elems[i] & 63));
        }

        // Build adjacency bitmask adj[a] = bitmask of b in [0..sz-1] with elems[a]*elems[b] in V
        uint32_t adj[32];
        memset(adj, 0, sz * sizeof(uint32_t));
        uint16_t logs[32];
        for (int i = 0; i < sz; i++) logs[i] = F.log_tab[elems[i]];

        int hi_deg = 0;
        for (int a = 0; a < sz; a++) {
            uint16_t la = logs[a];
            uint32_t mask = 0;
            for (int b = 0; b < sz; b++) {
                uint16_t p = F.exp_tab[la + logs[b]];
                if ((in_V[p >> 6] >> (p & 63)) & 1ULL) {
                    mask |= (1u << b);
                }
            }
            adj[a] = mask;
            if (__builtin_popcount(mask) >= d - 1) hi_deg++;
        }
        if (hi_deg < d) return false;

        graph_survivors.fetch_add(1, memory_order_relaxed);

        // Exact backtracking for (u_1..u_d, v_1..v_d) in V \ {0}:
        // u_i has adj to v_j (j != i) and NOT adj to v_i.
        // Choose u_1 < u_2 < ... < u_d from high-degree vertices, linearly independent.
        int hi_idx[32], nh = 0;
        for (int a = 0; a < sz; a++) {
            if (__builtin_popcount(adj[a]) >= d - 1) hi_idx[nh++] = a;
        }

        Basis V_basis;
        for (int i = 0; i < d; i++) V_basis.insert(basis_vecs[i]);
        Basis V1 = V_basis;
        bool ok1 = V1.insert(1);
        assert(ok1);

        int chosen_u[8];
        auto dfs_u = [&](auto&& self, int pos, int start, Basis u_bas) -> bool {
            if (pos == d) {
                // For each i in 0..d-1, candidate v_i must be in
                //   (intersection over r != i of adj[chosen_u[r]]) \ adj[chosen_u[i]]
                uint32_t v_cands[8];
                for (int i = 0; i < d; i++) {
                    uint32_t cand = ((1u << sz) - 1u) & ~adj[chosen_u[i]];
                    for (int r = 0; r < d; r++) {
                        if (r != i) cand &= adj[chosen_u[r]];
                    }
                    if (!cand) return false;
                    v_cands[i] = cand;
                }
                // Try all combinations of v_0..v_{d-1}
                int chosen_v[8];
                auto dfs_v = [&](auto&& self_v, int vp, Basis v_bas, Basis wv_bas) -> bool {
                    if (vp == d) {
                        lock_guard<mutex> lk(mtx);
                        if (!found.load()) {
                            sol_u.assign(k, 1);
                            sol_v.assign(k, 1);
                            for (int i = 0; i < d; i++) {
                                sol_u[i + 1] = elems[chosen_u[i]];
                                sol_v[i + 1] = elems[chosen_v[i]];
                            }
                            found.store(true);
                        }
                        return true;
                    }
                    uint32_t mask = v_cands[vp];
                    while (mask) {
                        int b = __builtin_ctz(mask);
                        mask &= mask - 1;
                        Basis vb2 = v_bas;
                        if (!vb2.insert(elems[b])) continue;
                        Basis wv2 = wv_bas;
                        uint16_t diag = F.mul(elems[chosen_u[vp]], elems[b]);
                        if (!wv2.insert(diag)) continue;
                        chosen_v[vp] = b;
                        if (self_v(self_v, vp + 1, vb2, wv2)) return true;
                    }
                    return false;
                };
                return dfs_v(dfs_v, 0, Basis(), V1);
            }
            for (int idx = start; idx < nh; idx++) {
                int a = hi_idx[idx];
                Basis ub2 = u_bas;
                if (!ub2.insert(elems[a])) continue;
                chosen_u[pos] = a;
                if (self(self, pos + 1, idx + 1, ub2)) return true;
            }
            return false;
        };

        return dfs_u(dfs_u, 0, 0, Basis());
    }

    bool run() {
        // Generate all RREF pivot patterns (d pivots from {1, ..., m-1})
        // Each pivot pattern gives a work unit to parallelize across threads.
        vector<vector<int>> patterns;
        vector<int> cur;
        auto gen_pat = [&](auto&& self, int start) -> void {
            if ((int)cur.size() == d) {
                patterns.push_back(cur);
                return;
            }
            for (int p = start; p < m; p++) {
                cur.push_back(p);
                self(self, p + 1);
                cur.pop_back();
            }
        };
        gen_pat(gen_pat, 1);

        int nthreads = max(1, (int)thread::hardware_concurrency());
        atomic<size_t> next_pat{0};
        vector<thread> pool;

        for (int t = 0; t < nthreads; t++) {
            pool.emplace_back([&]() {
                while (!found.load(memory_order_relaxed)) {
                    size_t pidx = next_pat.fetch_add(1);
                    if (pidx >= patterns.size()) break;
                    const auto& piv = patterns[pidx];
                    // Non-pivot bit positions for row r (bits < piv[r] that are not pivots)
                    // In RREF with pivots piv[0] < piv[1] < ... < piv[d-1]:
                    // Row r has bit piv[r] = 1, bits > piv[r] = 0, and bits in piv[0..r-1] = 0.
                    // Free bits for row r are all bits b in [0, piv[r]-1] not in piv[0..r-1].
                    vector<int> free_bits[8];
                    for (int r = 0; r < d; r++) {
                        for (int b = 0; b < piv[r]; b++) {
                            bool is_p = false;
                            for (int j = 0; j < r; j++) if (piv[j] == b) is_p = true;
                            if (!is_p) free_bits[r].push_back(b);
                        }
                    }
                    uint16_t basis_vecs[8];
                    uint64_t local_cnt = 0;
                    auto enum_rows = [&](auto&& self, int r) -> void {
                        if (found.load(memory_order_relaxed)) return;
                        if (r == d) {
                            local_cnt++;
                            check_subspace(basis_vecs);
                            return;
                        }
                        int nf = (int)free_bits[r].size();
                        uint32_t total = 1u << nf;
                        uint16_t base = (uint16_t)(1u << piv[r]);
                        for (uint32_t mask = 0; mask < total; mask++) {
                            uint16_t val = base;
                            for (int j = 0; j < nf; j++) {
                                if ((mask >> j) & 1u) val |= (uint16_t)(1u << free_bits[r][j]);
                            }
                            basis_vecs[r] = val;
                            self(self, r + 1);
                            if (found.load(memory_order_relaxed)) return;
                        }
                    };
                    enum_rows(enum_rows, 0);
                    subspaces_checked.fetch_add(local_cnt, memory_order_relaxed);
                }
            });
        }
        for (auto& th : pool) th.join();
        return found.load();
    }
};

int main(int argc, char** argv) {
    vector<pair<int,int>> cases = {{3,5}, {4,7}, {5,9}};
    if (argc >= 3) {
        cases = {{atoi(argv[1]), atoi(argv[2])}};
    }
    for (auto [k, m] : cases) {
        auto t0 = chrono::steady_clock::now();
        BilinearTightSolver S(k, m);
        bool ok = S.run();
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cout << "[BILINEAR EXACT] (" << k << "," << m << ")_2 poly=0x" << hex << S.F.poly << dec
             << ": " << (ok ? "EXISTS" : "EXHAUSTIVELY IMPOSSIBLE")
             << " | subspaces=" << S.subspaces_checked.load()
             << " | graph_surv=" << S.graph_survivors.load()
             << " | time=" << fixed << setprecision(3) << sec << "s" << endl;
        if (ok) {
            cout << "   u=[";
            for (int i = 0; i < k; i++) cout << (i ? "," : "") << S.sol_u[i];
            cout << "] v=[";
            for (int i = 0; i < k; i++) cout << (i ? "," : "") << S.sol_v[i];
            cout << "]" << endl;
        }
    }
    return 0;
}
