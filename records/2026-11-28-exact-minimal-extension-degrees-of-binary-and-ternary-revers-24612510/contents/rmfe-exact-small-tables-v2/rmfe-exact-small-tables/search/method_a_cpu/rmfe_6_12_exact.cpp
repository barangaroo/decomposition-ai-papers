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

// Exact GF(2^12) with poly x^12 + x^6 + x^4 + x + 1 (0x1053)
static constexpr int M = 12;
static constexpr uint32_t N = 1u << M; // 4096
static constexpr uint32_t POLY = (1u<<12) | (1u<<6) | (1u<<4) | (1u<<1) | 1u;

uint16_t exp_tab[2 * N];
uint16_t log_tab[N];
uint16_t sq_tab[N];
uint16_t frob_rep[N];

inline uint16_t gf_mul_slow(uint16_t a, uint16_t b) {
    uint32_t res = 0, aa = a;
    while (b) {
        if (b & 1) res ^= aa;
        aa <<= 1;
        if (aa & N) aa ^= POLY;
        b >>= 1;
    }
    return (uint16_t)res;
}

inline uint16_t gf_mul(uint16_t a, uint16_t b) {
    if (!a || !b) return 0;
    return exp_tab[log_tab[a] + log_tab[b]];
}

void init_gf() {
    // Find a primitive element
    uint16_t g = 2;
    for (; g < N; g++) {
        uint16_t x = 1;
        bool ok = true;
        for (int i = 1; i < (int)N - 1; i++) {
            x = gf_mul_slow(x, g);
            if (x == 1) { ok = false; break; }
        }
        if (ok) break;
    }
    uint16_t x = 1;
    for (int i = 0; i < (int)N - 1; i++) {
        exp_tab[i] = x;
        exp_tab[i + N - 1] = x;
        log_tab[x] = (uint16_t)i;
        x = gf_mul_slow(x, g);
    }
    log_tab[0] = 0;
    for (uint32_t a = 0; a < N; a++) sq_tab[a] = gf_mul_slow((uint16_t)a, (uint16_t)a);
    for (uint32_t a = 0; a < N; a++) {
        uint16_t mn = (uint16_t)a, cur = (uint16_t)a;
        for (int r = 0; r < M; r++) {
            if (cur < mn) mn = cur;
            cur = sq_tab[cur];
        }
        frob_rep[a] = mn;
    }
}

struct Basis12 {
    uint16_t b[12];
    int dim;
    inline Basis12() : dim(0) { memset(b, 0, sizeof(b)); }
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

// Enumerate all 2^dim elements of a basis into out[]
inline int enum_span(const Basis12& B, uint16_t* out) {
    out[0] = 0;
    int cnt = 1;
    for (int i = 0; i < 12; i++) {
        if (B.b[i]) {
            uint16_t v = B.b[i];
            for (int j = 0; j < cnt; j++) out[cnt + j] = out[j] ^ v;
            cnt <<= 1;
        }
    }
    return cnt;
}

atomic<bool> g_found{false};
vector<uint16_t> g_sol;
mutex g_mtx;
atomic<uint64_t> g_triples_checked{0};
atomic<uint64_t> g_dim5_triples{0};
atomic<uint64_t> g_dim6_survivors{0};

void check_dim5_case(uint16_t u1, uint16_t u2, uint16_t u3, const Basis12& V3) {
    // Recurse on u4 > u3
    for (uint32_t u4 = u3 + 1; u4 < N; u4++) {
        if (g_found.load(memory_order_relaxed)) return;
        Basis12 V4 = V3;
        V4.insert((uint16_t)u4);
        if (V4.dim > 6) continue;
        V4.insert(gf_mul(u1, (uint16_t)u4));
        if (V4.dim > 6) continue;
        V4.insert(gf_mul(u2, (uint16_t)u4));
        if (V4.dim > 6) continue;
        V4.insert(gf_mul(u3, (uint16_t)u4));
        if (V4.dim > 6) continue;

        Basis12 WV4 = V4;
        if (!WV4.insert(1)) continue;
        if (!WV4.insert(sq_tab[u1])) continue;
        if (!WV4.insert(sq_tab[u2])) continue;
        if (!WV4.insert(sq_tab[u3])) continue;
        if (!WV4.insert(sq_tab[u4])) continue;

        if (V4.dim == 6) {
            // u5 MUST lie in V4! Only 64 elements!
            uint16_t elems[64];
            int cnt = enum_span(V4, elems);
            for (int e = 0; e < cnt; e++) {
                uint16_t u5 = elems[e];
                if (u5 <= u4) continue;
                if (!V4.contains(gf_mul(u1, u5))) continue;
                if (!V4.contains(gf_mul(u2, u5))) continue;
                if (!V4.contains(gf_mul(u3, u5))) continue;
                if (!V4.contains(gf_mul((uint16_t)u4, u5))) continue;
                if (!WV4.contains(sq_tab[u5])) {
                    lock_guard<mutex> lk(g_mtx);
                    if (!g_found.load()) {
                        g_sol = {1, u1, u2, u3, (uint16_t)u4, u5};
                        g_found.store(true);
                    }
                    return;
                }
            }
        } else {
            // V4.dim <= 5: rare! Full scan for u5 > u4
            for (uint32_t u5 = u4 + 1; u5 < N; u5++) {
                Basis12 V5 = V4;
                V5.insert((uint16_t)u5);
                if (V5.dim > 6) continue;
                V5.insert(gf_mul(u1, (uint16_t)u5));
                if (V5.dim > 6) continue;
                V5.insert(gf_mul(u2, (uint16_t)u5));
                if (V5.dim > 6) continue;
                V5.insert(gf_mul(u3, (uint16_t)u5));
                if (V5.dim > 6) continue;
                V5.insert(gf_mul((uint16_t)u4, (uint16_t)u5));
                if (V5.dim > 6) continue;
                Basis12 WV5 = V5;
                if (!WV5.insert(1)) continue;
                if (!WV5.insert(sq_tab[u1])) continue;
                if (!WV5.insert(sq_tab[u2])) continue;
                if (!WV5.insert(sq_tab[u3])) continue;
                if (!WV5.insert(sq_tab[u4])) continue;
                if (!WV5.insert(sq_tab[u5])) continue;
                lock_guard<mutex> lk(g_mtx);
                if (!g_found.load()) {
                    g_sol = {1, u1, u2, u3, (uint16_t)u4, (uint16_t)u5};
                    g_found.store(true);
                }
                return;
            }
        }
    }
}

void process_u1(uint16_t u1) {
    uint16_t sq1 = sq_tab[u1];
    uint16_t log_u1 = log_tab[u1];
    uint64_t local_triples = 0, local_dim5 = 0, local_surv = 0;

    for (uint32_t u2 = u1 + 1; u2 < N; u2++) {
        if (g_found.load(memory_order_relaxed)) return;
        if (frob_rep[u2] < u1) continue;
        uint16_t p12 = exp_tab[log_u1 + log_tab[u2]];
        uint16_t sq2 = sq_tab[u2];

        Basis12 V2;
        V2.insert(u1);
        V2.insert((uint16_t)u2);
        V2.insert(p12);
        // Quick check: 1, sq1, sq2 independent mod V2
        Basis12 WV2 = V2;
        if (!WV2.insert(1) || !WV2.insert(sq1) || !WV2.insert(sq2)) continue;

        uint16_t log_u2 = log_tab[u2];
        for (uint32_t u3 = u2 + 1; u3 < N; u3++) {
            if (frob_rep[u3] < u1) continue;
            local_triples++;

            uint16_t log_u3 = log_tab[u3];
            uint16_t p13 = exp_tab[log_u1 + log_u3];
            uint16_t p23 = exp_tab[log_u2 + log_u3];

            Basis12 V3 = V2;
            V3.insert((uint16_t)u3);
            V3.insert(p13);
            V3.insert(p23);

            // Check 1, sq1, sq2, sq3 independent mod V3
            Basis12 WV3 = V3;
            if (!WV3.insert(1)) continue;
            if (!WV3.insert(sq1)) continue;
            if (!WV3.insert(sq2)) continue;
            if (!WV3.insert(sq_tab[u3])) continue;

            if (V3.dim <= 5) {
                local_dim5++;
                check_dim5_case(u1, (uint16_t)u2, (uint16_t)u3, V3);
                if (g_found.load(memory_order_relaxed)) return;
            } else {
                // V3.dim == 6! V is FIXED = V3!
                // Find all c in V3 with c > u3 and u1*c, u2*c, u3*c in V3
                local_surv++;
                uint16_t elems[64];
                int cnt = enum_span(V3, elems);
                uint16_t cands[64];
                int nc = 0;
                for (int e = 0; e < cnt; e++) {
                    uint16_t c = elems[e];
                    if (c <= u3) continue;
                    uint16_t lc = log_tab[c];
                    if (!V3.contains(exp_tab[log_u1 + lc])) continue;
                    if (!V3.contains(exp_tab[log_u2 + lc])) continue;
                    if (!V3.contains(exp_tab[log_u3 + lc])) continue;
                    if (WV3.contains(sq_tab[c])) continue;
                    cands[nc++] = c;
                }
                if (nc >= 2) {
                    for (int a = 0; a < nc; a++) {
                        uint16_t u4 = cands[a];
                        uint16_t l4 = log_tab[u4];
                        Basis12 WV4 = WV3;
                        WV4.insert(sq_tab[u4]);
                        for (int b = a + 1; b < nc; b++) {
                            uint16_t u5 = cands[b];
                            if (!V3.contains(exp_tab[l4 + log_tab[u5]])) continue;
                            if (!WV4.contains(sq_tab[u5])) {
                                lock_guard<mutex> lk(g_mtx);
                                if (!g_found.load()) {
                                    g_sol = {1, u1, (uint16_t)u2, (uint16_t)u3, u4, u5};
                                    g_found.store(true);
                                }
                                return;
                            }
                        }
                    }
                }
            }
        }
    }
    g_triples_checked.fetch_add(local_triples, memory_order_relaxed);
    g_dim5_triples.fetch_add(local_dim5, memory_order_relaxed);
    g_dim6_survivors.fetch_add(local_surv, memory_order_relaxed);
}

int main(int argc, char** argv) {
    init_gf();
    vector<uint16_t> reps;
    for (uint32_t a = 2; a < N; a++) {
        if (frob_rep[a] == a) reps.push_back((uint16_t)a);
    }
    int limit = (argc >= 2) ? atoi(argv[1]) : (int)reps.size();
    limit = min(limit, (int)reps.size());
    int nthreads = (int)thread::hardware_concurrency();
    if (nthreads < 1) nthreads = 4;
    cout << "GF(2^12) exact (6, 12)_2 search: " << limit << "/" << reps.size()
         << " Frobenius reps, " << nthreads << " threads" << endl;

    auto t0 = chrono::steady_clock::now();
    atomic<int> next_idx{0};
    vector<thread> pool;
    for (int t = 0; t < nthreads; t++) {
        pool.emplace_back([&]() {
            while (true) {
                int i = next_idx.fetch_add(1);
                if (i >= limit || g_found.load(memory_order_relaxed)) break;
                process_u1(reps[i]);
            }
        });
    }
    for (auto& th : pool) th.join();
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();

    cout << "DONE in " << fixed << setprecision(2) << sec << "s | triples=" << g_triples_checked.load()
         << " | dim5=" << g_dim5_triples.load() << " | dim6_surv=" << g_dim6_survivors.load() << endl;
    if (g_found.load()) {
        cout << "(6, 12)_2: EXISTS! u=[";
        for (size_t i = 0; i < g_sol.size(); i++) cout << (i ? "," : "") << g_sol[i];
        cout << "]" << endl;
    } else if (limit == (int)reps.size()) {
        cout << "(6, 12)_2: EXHAUSTIVELY IMPOSSIBLE!" << endl;
    } else {
        cout << "(6, 12)_2: none found in first " << limit << " reps" << endl;
    }
    return 0;
}
