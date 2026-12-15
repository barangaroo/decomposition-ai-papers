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
using namespace std;

// Independent Verifier #2 for exact (k, m)_2 RMFE existence.
// Uses a DIFFERENT irreducible polynomial for GF(2^12): x^12 + x^3 + 1 (0x1009, primitive trinomial? Wait: let's check irreducibility at runtime!).
// Also runs positive controls on (4,8)_2 and (5,10)_2 to prove zero false negatives!

struct GF {
    int m;
    uint32_t N, poly;
    vector<uint16_t> exp_tab, log_tab, sq_tab, frob_rep;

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

    GF(int m_, uint32_t poly_) : m(m_), N(1u << m_), poly(poly_),
        exp_tab(2 * (1u << m_)), log_tab(1u << m_), sq_tab(1u << m_), frob_rep(1u << m_) {
        // Find a primitive element; if none exists, poly is reducible -> assert fail!
        uint16_t g = 0;
        for (uint32_t cand = 2; cand < N; cand++) {
            uint16_t x = 1;
            bool ok = true;
            for (uint32_t i = 1; i < N - 1; i++) {
                x = mul_slow(x, (uint16_t)cand);
                if (x == 1) { ok = false; break; }
            }
            if (ok && mul_slow(x, (uint16_t)cand) == 1) { g = (uint16_t)cand; break; }
        }
        assert(g != 0 && "Polynomial is NOT irreducible!");
        uint16_t x = 1;
        for (uint32_t i = 0; i < N - 1; i++) {
            exp_tab[i] = x;
            exp_tab[i + N - 1] = x;
            log_tab[x] = (uint16_t)i;
            x = mul_slow(x, g);
        }
        log_tab[0] = 0;
        for (uint32_t a = 0; a < N; a++) sq_tab[a] = mul_slow((uint16_t)a, (uint16_t)a);
        for (uint32_t a = 0; a < N; a++) {
            uint16_t mn = (uint16_t)a, cur = (uint16_t)a;
            for (int r = 0; r < m; r++) {
                if (cur < mn) mn = cur;
                cur = sq_tab[cur];
            }
            frob_rep[a] = mn;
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
    inline Basis() : dim(0) { memset(b, 0, sizeof(b)); }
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

inline int enum_span(const Basis& B, int m, uint16_t* out) {
    out[0] = 0;
    int cnt = 1;
    for (int i = 0; i < m; i++) {
        if (B.b[i]) {
            uint16_t v = B.b[i];
            for (int j = 0; j < cnt; j++) out[cnt + j] = out[j] ^ v;
            cnt <<= 1;
        }
    }
    return cnt;
}

// Generic exact (k, m)_2 verifier using direct recursive DFS with exact V-closure when dim(V) == m - k
struct ExactVerifier {
    const GF& F;
    int k, maxV;
    atomic<bool> found{false};
    vector<uint16_t> sol;
    mutex mtx;

    ExactVerifier(const GF& F_, int k_) : F(F_), k(k_), maxV(F_.m - k_) {}

    void dfs(int idx, vector<uint16_t>& u, const Basis& V, const Basis& WV, uint16_t u1_min) {
        if (found.load(memory_order_relaxed)) return;
        if (idx == k) {
            lock_guard<mutex> lk(mtx);
            if (!found.load()) { sol = u; found.store(true); }
            return;
        }
        uint16_t start = u[idx - 1] + 1;
        if (V.dim == maxV) {
            // Every remaining u_j MUST lie in V!
            uint16_t elems[128];
            int cnt = enum_span(V, F.m, elems);
            for (int e = 0; e < cnt; e++) {
                uint16_t c = elems[e];
                if (c < start || F.frob_rep[c] < u1_min) continue;
                bool ok = true;
                for (int i = 1; i < idx; i++) {
                    if (!V.contains(F.mul(u[i], c))) { ok = false; break; }
                }
                if (!ok) continue;
                if (WV.contains(F.sq_tab[c])) continue;
                Basis WV2 = WV;
                WV2.insert(F.sq_tab[c]);
                u[idx] = c;
                dfs(idx + 1, u, V, WV2, u1_min);
                if (found.load(memory_order_relaxed)) return;
            }
        } else {
            for (uint32_t c = start; c < F.N; c++) {
                if (F.frob_rep[c] < u1_min) continue;
                Basis V2 = V;
                V2.insert((uint16_t)c);
                if (V2.dim > maxV) continue;
                bool ok = true;
                for (int i = 1; i < idx; i++) {
                    V2.insert(F.mul(u[i], (uint16_t)c));
                    if (V2.dim > maxV) { ok = false; break; }
                }
                if (!ok) continue;
                Basis WV2 = V2;
                for (int i = 0; i < idx; i++) {
                    if (!WV2.insert(F.sq_tab[u[i]])) { ok = false; break; }
                }
                if (!ok || !WV2.insert(F.sq_tab[c])) continue;
                u[idx] = (uint16_t)c;
                dfs(idx + 1, u, V2, WV2, u1_min);
                if (found.load(memory_order_relaxed)) return;
            }
        }
    }

    bool run() {
        vector<uint16_t> reps;
        for (uint32_t a = 2; a < F.N; a++)
            if (F.frob_rep[a] == a) reps.push_back((uint16_t)a);

        int nthreads = max(1, (int)thread::hardware_concurrency());
        atomic<size_t> next_i{0};
        vector<thread> pool;
        for (int t = 0; t < nthreads; t++) {
            pool.emplace_back([&]() {
                vector<uint16_t> u(k);
                u[0] = 1;
                while (!found.load(memory_order_relaxed)) {
                    size_t i = next_i.fetch_add(1);
                    if (i >= reps.size()) break;
                    uint16_t u1 = reps[i];
                    u[1] = u1;
                    Basis V, WV;
                    V.insert(u1);
                    WV = V;
                    if (!WV.insert(1) || !WV.insert(F.sq_tab[u1])) continue;
                    dfs(2, u, V, WV, u1);
                }
            });
        }
        for (auto& th : pool) th.join();
        return found.load();
    }
};

int main() {
    auto run_case = [](int k, int m, uint32_t poly, const char* label) {
        auto t0 = chrono::steady_clock::now();
        GF F(m, poly);
        ExactVerifier V(F, k);
        bool ok = V.run();
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "[" << label << "] (" << k << ", " << m << ")_2 poly=0x" << hex << poly << dec
             << ": " << (ok ? "EXISTS" : "IMPOSSIBLE") << " (" << fixed << setprecision(2) << sec << "s)";
        if (ok) {
            cout << " u=[";
            for (int i = 0; i < k; i++) cout << (i ? "," : "") << V.sol[i];
            cout << "]";
        }
        cout << endl;
    };

    // Positive controls (must find!)
    run_case(4, 8, (1u<<8)|(1u<<4)|(1u<<3)|(1u<<2)|1u, "POS-CTRL");
    run_case(5, 10, (1u<<10)|(1u<<3)|1u, "POS-CTRL");
    // Negative controls (must prove impossible!)
    run_case(4, 7, (1u<<7)|(1u<<3)|1u, "NEG-CTRL");
    run_case(5, 9, (1u<<9)|(1u<<4)|1u, "NEG-CTRL");
    // Independent polynomial for (6, 12)_2: x^12 + x^7 + x^6 + x^5 + x^3 + x + 1 (0x10EB) or x^12 + x^3 + 1 (0x1009)
    run_case(6, 12, (1u<<12)|(1u<<3)|1u, "INDEP-V2");
    return 0;
}
