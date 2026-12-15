/*
 * Exact Lossless Mutually-Intersecting (MI) Pair Orbit Enumerator for ALL 31x31 [12, 6, 6]_5 Pairs
 * Zero floating-point arithmetic; 100% exact GF(5) and integer arithmetic.
 * Strict Stage 1 cap: <= 4 threads.
 *
 * Uses Schreier-Sims lex-min left-coset canonicalization for S_12 / A_mon(M_b)
 * + simultaneous 31-bit target bitmask pruning over S_6(M_a)^c
 * + exact left-stabilizer A_mon(M_a) orbit reduction (+ transpose symmetry for a == b).
 */
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

using Perm12 = array<int, 12>;
using Mat6x12 = array<array<uint8_t, 12>, 6>;

static constexpr uint8_t sub5[5][5] = {
    {0,4,3,2,1},{1,0,4,3,2},{2,1,0,4,3},{3,2,1,0,4},{4,3,2,1,0}
};
static constexpr uint8_t mul5[5][5] = {
    {0,0,0,0,0},{0,1,2,3,4},{0,2,4,1,3},{0,3,1,4,2},{0,4,3,2,1}
};
static constexpr uint8_t inv5[5] = {0, 1, 3, 2, 4};

Perm12 compose12(const Perm12 &a, const Perm12 &b) {
    Perm12 r;
    for (int i = 0; i < 12; i++) r[i] = a[b[i]];
    return r;
}

Perm12 invert12(const Perm12 &a) {
    Perm12 r;
    for (int i = 0; i < 12; i++) r[a[i]] = i;
    return r;
}

inline uint64_t pack_perm(const Perm12 &p) {
    uint64_t v = 0;
    for (int i = 0; i < 12; i++) v = (v << 4) | static_cast<uint64_t>(p[i]);
    return v;
}

inline Perm12 unpack_perm(uint64_t v) {
    Perm12 p;
    for (int i = 11; i >= 0; i--) { p[i] = static_cast<int>(v & 15ULL); v >>= 4; }
    return p;
}

int dim_W_perm(const Mat6x12 &G1, const Mat6x12 &G2, const Perm12 &pi) {
    uint8_t M[36][12];
    for (int r = 0; r < 6; r++)
        for (int s = 0; s < 6; s++)
            for (int j = 0; j < 12; j++)
                M[r * 6 + s][pi[j]] = mul5[G1[r][pi[j]]][G2[s][j]];
    int rk = 0;
    for (int c = 0; c < 12 && rk < 36; c++) {
        int pv = -1;
        for (int r = rk; r < 36; r++) if (M[r][c]) { pv = r; break; }
        if (pv == -1) continue;
        if (pv != rk) for (int j = c; j < 12; j++) swap(M[rk][j], M[pv][j]);
        uint8_t ip = inv5[M[rk][c]];
        for (int j = c; j < 12; j++) M[rk][j] = mul5[M[rk][j]][ip];
        for (int r = 0; r < 36; r++) {
            if (r != rk && M[r][c]) {
                uint8_t f = M[r][c];
                for (int j = c; j < 12; j++) M[r][j] = sub5[M[r][j]][mul5[f][M[rk][j]]];
            }
        }
        rk++;
    }
    return rk;
}

struct ClassRec {
    int id = 0;
    int num_s6 = 0;
    int self_comp = 0;
    int paut_sz = 0;
    int dim_w_gg = 0;
    int diag_sd = 0;
    int euc_sd = 0;
    Mat6x12 G{};
    vector<int> S6;
    array<bool, 4096> inS6{};
    vector<Perm12> perm_mon;
};

struct CosetPlan {
    int b = 0;
    array<int, 12> p{};       // vertex ordering p[0..11]
    array<int, 12> inv_p{};   // inv_p[v] = index k with p[k] == v
    array<int, 12> pred_mask{}; // bitmask of i < k with sigma[p[i]] < sigma[p[k]]
    array<int, 12> desc_cnt{};  // count of j > k with sigma[p[k]] < sigma[p[j]] (transitive closure)
    array<vector<array<uint8_t, 6>>, 12> blks_at; // S6 blocks (in p-index coords) whose max p-index == k
    array<vector<array<uint8_t, 6>>, 12> comp_blks_at; // not needed, blks_at covers all S6 blocks
};

CosetPlan build_plan(const ClassRec &cb) {
    CosetPlan pl;
    pl.b = cb.id;
    bool picked[12] = {};
    vector<Perm12> stab = cb.perm_mon;

    // Step 1: pick vertices greedily from largest orbit of current pointwise stabilizer while |stab| > 1
    int pos = 0;
    while (stab.size() > 1 && pos < 12) {
        int best_v = -1, best_os = -1;
        for (int v = 0; v < 12; v++) {
            if (picked[v]) continue;
            int mask = 0;
            for (const auto &g : stab) mask |= (1 << g[v]);
            int os = __builtin_popcount(mask);
            if (os > best_os) { best_os = os; best_v = v; }
        }
        pl.p[pos++] = best_v;
        picked[best_v] = true;
        vector<Perm12> nstab;
        for (const auto &g : stab) if (g[best_v] == best_v) nstab.push_back(g);
        stab = std::move(nstab);
    }

    // Step 2: pick remaining vertices to maximize blocks of S_6(M_b) completed early!
    int cur_mask = 0;
    for (int i = 0; i < pos; i++) cur_mask |= (1 << pl.p[i]);
    while (pos < 12) {
        int best_v = -1, best_score = -1;
        for (int v = 0; v < 12; v++) {
            if (picked[v]) continue;
            int nm = cur_mask | (1 << v);
            int score = 0;
            for (int blk : cb.S6) {
                if ((blk & nm) == blk) score += 1000;
                else {
                    int ov = __builtin_popcount(blk & nm);
                    if (ov >= 4) score += ov * ov;
                }
            }
            if (score > best_score) { best_score = score; best_v = v; }
        }
        pl.p[pos++] = best_v;
        picked[best_v] = true;
        cur_mask |= (1 << best_v);
    }

    for (int i = 0; i < 12; i++) pl.inv_p[pl.p[i]] = i;

    // Build exact Schreier-Sims lex-min DAG for A_mon(M_b) under ordering p[0..11]
    bool lt[12][12] = {};
    for (const auto &u : cb.perm_mon) {
        int i0 = -1;
        for (int i = 0; i < 12; i++) {
            if (u[pl.p[i]] != pl.p[i]) { i0 = i; break; }
        }
        if (i0 == -1) continue; // identity
        int j = pl.inv_p[u[pl.p[i0]]];
        assert(j > i0);
        lt[i0][j] = true;
    }
    // Transitive closure
    for (int k = 0; k < 12; k++)
        for (int i = 0; i < 12; i++)
            if (lt[i][k])
                for (int j = 0; j < 12; j++)
                    if (lt[k][j]) lt[i][j] = true;

    for (int k = 0; k < 12; k++) {
        int pm = 0, dc = 0;
        for (int i = 0; i < k; i++) if (lt[i][k]) pm |= (1 << i);
        for (int j = k + 1; j < 12; j++) if (lt[k][j]) dc++;
        pl.pred_mask[k] = pm;
        pl.desc_cnt[k] = dc;
    }

    // Group S_6(M_b) blocks by their max p-index
    int tot_b = 0;
    for (int blk : cb.S6) {
        array<uint8_t, 6> idx{};
        int n = 0;
        for (int i = 0; i < 12; i++) {
            if ((blk >> pl.p[i]) & 1) idx[n++] = static_cast<uint8_t>(i);
        }
        assert(n == 6);
        int mx = idx[5];
        pl.blks_at[mx].push_back(idx);
        tot_b++;
    }
    assert(tot_b == cb.num_s6);
    return pl;
}

uint64_t canonical_coset_key(const Perm12 &sig, const vector<Perm12> &aut_b) {
    uint64_t best = ~0ULL;
    for (const auto &u : aut_b) {
        uint64_t k = 0;
        for (int i = 0; i < 12; i++) k = (k << 4) | static_cast<uint64_t>(sig[u[i]]);
        if (k < best) best = k;
    }
    return best;
}

int main(int argc, char **argv) {
    string dir = (argc >= 2) ? string(argv[1]) : string(".");
    auto t0 = chrono::steady_clock::now();

    // Load 31 classes
    vector<ClassRec> cls;
    {
        ifstream fin(dir + "/classes_31.txt");
        assert(fin.good());
        int K;
        fin >> K;
        assert(K == 31);
        cls.resize(K);
        for (int i = 0; i < K; i++) {
            auto &c = cls[i];
            fin >> c.id >> c.num_s6 >> c.self_comp >> c.paut_sz >> c.dim_w_gg >> c.diag_sd >> c.euc_sd;
            assert(c.id == i);
            for (int r = 0; r < 6; r++)
                for (int j = 0; j < 12; j++) { int x; fin >> x; c.G[r][j] = static_cast<uint8_t>(x); }
            c.S6.resize(c.num_s6);
            c.inS6.fill(false);
            for (int j = 0; j < c.num_s6; j++) {
                fin >> c.S6[j];
                c.inS6[c.S6[j]] = true;
            }
            c.perm_mon.resize(c.paut_sz);
            for (int e = 0; e < c.paut_sz; e++)
                for (int j = 0; j < 12; j++) fin >> c.perm_mon[e][j];
        }
    }
    const int K = 31;

    // Precompute comp_mask[m] (bit a set iff m in S_6(M_a)^c)
    uint32_t comp_mask[4096] = {};
    for (int a = 0; a < K; a++) {
        for (int blk : cls[a].S6) {
            comp_mask[0xFFF ^ blk] |= (1u << a);
        }
    }

    // Order classes by DECREASING |PAut_mon| so u <= v puts LARGER |PAut| on b = order[u]!
    vector<int> order(K);
    for (int i = 0; i < K; i++) order[i] = i;
    sort(order.begin(), order.end(), [&](int x, int y) {
        if (cls[x].paut_sz != cls[y].paut_sz) return cls[x].paut_sz > cls[y].paut_sz;
        return x < y;
    });

    // Self-test Schreier-Sims coset enumeration on M_30 (|PAut|=660, 12!/660 = 725,760)
    // and M_28 (|PAut|=120, 12!/120 = 3,991,680)!
    for (int test_cid : {30, 28}) {
        CosetPlan pl = build_plan(cls[test_cid]);
        long long cnt = 0;
        int val[12];
        function<void(int, int)> test_dfs = [&](int k, int unused) {
            if (k == 12) { cnt++; return; }
            int lb = 0, pm = pl.pred_mask[k];
            while (pm) { int i = __builtin_ctz(pm); pm &= pm - 1; if (val[i] + 1 > lb) lb = val[i] + 1; }
            int need_above = pl.desc_cnt[k];
            int avail = unused & (~((1 << lb) - 1));
            while (avail) {
                int v = __builtin_ctz(avail);
                avail &= avail - 1;
                if (__builtin_popcount(unused & (~((1 << (v + 1)) - 1))) < need_above) break;
                val[k] = v;
                test_dfs(k + 1, unused ^ (1 << v));
            }
        };
        test_dfs(0, 0xFFF);
        long long expected = 479001600LL / cls[test_cid].paut_sz;
        assert(cnt == expected);
        cout << "[OK] Schreier-Sims coset self-test on M_" << test_cid
             << " (|PAut|=" << cls[test_cid].paut_sz << "): EXACTLY " << cnt << " == 12!/|PAut| cosets!\n" << flush;
    }

    // Now run exact MI coset enumeration for ALL u = 0..30 (b = order[u], target a = order[v] for all v >= u)!
    // Parallelize across u (and for large u with small |PAut|, parallelize at depth 1-2? Actually 4 threads over u=0..30
    // works great, except u=29,30 are single items — let's split work into tasks by fixing top-level choices for small |PAut|!).
    struct SearchJob {
        int u;
        int b;
        uint32_t target_mask;
        int fixed_k; // number of prefix positions fixed (0, 1, or 2)
        int fixed_val[2];
    };

    vector<CosetPlan> plans(K);
    vector<SearchJob> jobs;
    for (int u = 0; u < K; u++) {
        int b = order[u];
        plans[b] = build_plan(cls[b]);
        uint32_t tmask = 0;
        for (int v = u; v < K; v++) tmask |= (1u << order[v]);
        // For small |PAut| (<= 8), split at depth 0 (12 subjobs) so 4 threads stay balanced!
        if (cls[b].paut_sz <= 8 && plans[b].desc_cnt[0] < 11) {
            int need_above = plans[b].desc_cnt[0];
            for (int v0 = 0; v0 < 12; v0++) {
                if (11 - v0 < need_above) break;
                jobs.push_back({u, b, tmask, 1, {v0, 0}});
            }
        } else {
            jobs.push_back({u, b, tmask, 0, {0, 0}});
        }
    }

    cout << "[INFO] Launching exact MI enumeration across ALL 496 unordered class pairs ("
         << jobs.size() << " work units, 4 threads)...\n" << flush;

    // Store found MI permutations per (a, b) where a = order[v], b = order[u], u <= v!
    // Actually store canonical coset key (uint64_t) for each MI coset!
    vector<vector<vector<uint64_t>>> mi_cosets_uv(K, vector<vector<uint64_t>>(K));
    vector<atomic<long long>> u_leaves(K);
    vector<atomic<long long>> u_mi_hits(K);
    for (int i = 0; i < K; i++) { u_leaves[i] = 0; u_mi_hits[i] = 0; }
    mutex store_mtx;
    atomic<size_t> next_job{0};
    atomic<size_t> done_jobs{0};

    auto worker = [&]() {
        while (true) {
            size_t ji = next_job.fetch_add(1);
            if (ji >= jobs.size()) break;
            const auto &jb = jobs[ji];
            const CosetPlan &pl = plans[jb.b];
            const auto &aut_b = cls[jb.b].perm_mon;

            int val[12];
            int start_k = jb.fixed_k;
            int start_unused = 0xFFF;
            for (int i = 0; i < start_k; i++) {
                val[i] = jb.fixed_val[i];
                start_unused ^= (1 << val[i]);
            }

            long long local_leaves = 0;
            long long local_hits = 0;
            // Local buffer: pair (a, canon_key)
            vector<pair<int, uint64_t>> local_found;

            // Fast block check at depth k
            auto dfs = [&](auto &&self, int k, int unused, uint32_t alive) -> void {
                if (k == 12) {
                    local_leaves++;
                    if (alive) {
                        Perm12 sig{};
                        for (int i = 0; i < 12; i++) sig[pl.p[i]] = val[i];
                        uint64_t ckey = canonical_coset_key(sig, aut_b);
                        uint32_t tmp = alive;
                        while (tmp) {
                            int a = __builtin_ctz(tmp);
                            tmp &= tmp - 1;
                            local_found.push_back({a, ckey});
                            local_hits++;
                        }
                    }
                    return;
                }
                int lb = 0, pm = pl.pred_mask[k];
                while (pm) {
                    int i = __builtin_ctz(pm);
                    pm &= pm - 1;
                    if (val[i] + 1 > lb) lb = val[i] + 1;
                }
                int need_above = pl.desc_cnt[k];
                int avail = unused & (~((1 << lb) - 1));
                const auto &blks = pl.blks_at[k];
                const bool has_blks = !blks.empty();

                while (avail) {
                    int v = __builtin_ctz(avail);
                    avail &= avail - 1;
                    if (need_above && __builtin_popcount(unused & (~((1 << (v + 1)) - 1))) < need_above) break;
                    val[k] = v;
                    uint32_t nalive = alive;
                    if (has_blks) {
                        for (const auto &idx : blks) {
                            int nb = (1 << val[idx[0]]) | (1 << val[idx[1]]) | (1 << val[idx[2]])
                                   | (1 << val[idx[3]]) | (1 << val[idx[4]]) | (1 << val[idx[5]]);
                            nalive &= ~comp_mask[nb];
                            if (!nalive) break;
                        }
                        if (!nalive) continue;
                    }
                    self(self, k + 1, unused ^ (1 << v), nalive);
                }
            };

            dfs(dfs, start_k, start_unused, jb.target_mask);
            u_leaves[jb.u].fetch_add(local_leaves);
            u_mi_hits[jb.u].fetch_add(local_hits);

            if (!local_found.empty()) {
                lock_guard<mutex> lk(store_mtx);
                for (const auto &[a, ckey] : local_found) {
                    mi_cosets_uv[a][jb.b].push_back(ckey);
                }
            }
            size_t dj = done_jobs.fetch_add(1) + 1;
            if (dj % 20 == 0 || dj == jobs.size()) {
                auto now = chrono::steady_clock::now();
                long long ms = chrono::duration_cast<chrono::milliseconds>(now - t0).count();
                lock_guard<mutex> lk(store_mtx);
                cout << "  [progress] jobs " << dj << "/" << jobs.size()
                     << " elapsed=" << ms << " ms\n" << flush;
            }
        }
    };

    vector<thread> threads;
    for (int t = 0; t < 4; t++) threads.emplace_back(worker);
    for (auto &th : threads) th.join();

    auto t_enum = chrono::steady_clock::now();
    cout << "[OK] Finished exact MI coset enumeration across ALL 496 pairs in "
         << chrono::duration_cast<chrono::milliseconds>(t_enum - t0).count() << " ms!\n\n";

    // Now reduce each pair (a, b) (with u <= v, b = order[u], a = order[v]) to exact orbits under A_mon(M_a)
    // (+ transpose symmetry for a == b), AND verify every MI coset directly!
    long long grand_unord_mi_cosets = 0;
    long long grand_ord_mi_cosets = 0;
    long long grand_unord_mi_orbits = 0;
    long long grand_ord_mi_orbits = 0;
    int nonzero_pairs = 0;
    int zero_pairs = 0;

    struct OrbitRec {
        int a, b;
        Perm12 sig;
        int orb_sz;
        int dim_w;
    };
    vector<OrbitRec> all_unord_orbits;
    map<int, long long> dim_w_hist;

    // Also track per-class survival!
    vector<long long> class_unord_orbits(K, 0);
    vector<long long> class_mi_cosets(K, 0);

    for (int u = 0; u < K; u++) {
        int b = order[u];
        for (int v = u; v < K; v++) {
            int a = order[v];
            auto &vec = mi_cosets_uv[a][b];
            sort(vec.begin(), vec.end());
            // Assert all coset keys are strictly unique!
            for (size_t i = 1; i < vec.size(); i++) assert(vec[i] != vec[i - 1]);

            long long n_cosets = static_cast<long long>(vec.size());
            if (n_cosets == 0) {
                zero_pairs++;
                continue;
            }
            nonzero_pairs++;
            grand_unord_mi_cosets += n_cosets;
            grand_ord_mi_cosets += n_cosets;
            if (a != b) {
                long long num = n_cosets * cls[b].paut_sz;
                assert(num % cls[a].paut_sz == 0);
                grand_ord_mi_cosets += num / cls[a].paut_sz;
            }

            // Build hash map key -> index
            unordered_map<uint64_t, int> key2id;
            key2id.reserve(vec.size() * 2);
            for (size_t i = 0; i < vec.size(); i++) key2id[vec[i]] = static_cast<int>(i);

            // (i) Ordered orbits under left action A_mon(M_a)
            vector<uint8_t> vis_o(vec.size(), 0);
            long long n_ord_orbs = 0, ord_sum = 0;
            for (size_t i = 0; i < vec.size(); i++) {
                if (vis_o[i]) continue;
                Perm12 sig = unpack_perm(vec[i]);
                // Direct verification of mutual intersection on first rep of each orbit!
                for (int blk : cls[b].S6) {
                    int nb = 0, tmp = blk;
                    while (tmp) { int bit = __builtin_ctz(tmp); tmp &= tmp - 1; nb |= (1 << sig[bit]); }
                    assert(!cls[a].inS6[0xFFF ^ nb]);
                }
                int sz = 0;
                for (const auto &g : cls[a].perm_mon) {
                    uint64_t nk = canonical_coset_key(compose12(g, sig), cls[b].perm_mon);
                    auto it = key2id.find(nk);
                    assert(it != key2id.end());
                    if (!vis_o[it->second]) { vis_o[it->second] = 1; sz++; }
                }
                n_ord_orbs++;
                ord_sum += sz;
                if (a != b) {
                    int dw = dim_W_perm(cls[a].G, cls[b].G, sig);
                    dim_w_hist[dw]++;
                    all_unord_orbits.push_back({a, b, sig, sz, dw});
                }
            }
            assert(ord_sum == n_cosets);
            grand_ord_mi_orbits += (a == b) ? n_ord_orbs : (2 * n_ord_orbs);

            // (ii) For a == b, unordered orbits under A_mon(M_a) + inversion
            long long n_unord_orbs = n_ord_orbs;
            if (a == b) {
                vector<uint8_t> vis_t(vec.size(), 0);
                n_unord_orbs = 0;
                long long tsum = 0;
                for (size_t i = 0; i < vec.size(); i++) {
                    if (vis_t[i]) continue;
                    queue<int> q;
                    vis_t[i] = 1; q.push(static_cast<int>(i));
                    int sz = 0;
                    while (!q.empty()) {
                        int cur = q.front(); q.pop();
                        sz++;
                        Perm12 usig = unpack_perm(vec[cur]);
                        // Inversion
                        uint64_t ik = canonical_coset_key(invert12(usig), cls[b].perm_mon);
                        auto it_i = key2id.find(ik);
                        assert(it_i != key2id.end());
                        if (!vis_t[it_i->second]) { vis_t[it_i->second] = 1; q.push(it_i->second); }
                        // Left action
                        for (const auto &g : cls[a].perm_mon) {
                            uint64_t nk = canonical_coset_key(compose12(g, usig), cls[b].perm_mon);
                            auto it_g = key2id.find(nk);
                            assert(it_g != key2id.end());
                            if (!vis_t[it_g->second]) { vis_t[it_g->second] = 1; q.push(it_g->second); }
                        }
                    }
                    tsum += sz;
                    n_unord_orbs++;
                    Perm12 sig = unpack_perm(vec[i]);
                    int dw = dim_W_perm(cls[a].G, cls[b].G, sig);
                    dim_w_hist[dw]++;
                    all_unord_orbits.push_back({a, b, sig, sz, dw});
                }
                assert(tsum == n_cosets);
            }
            grand_unord_mi_orbits += n_unord_orbs;
            class_unord_orbits[a] += n_unord_orbs;
            if (a != b) class_unord_orbits[b] += n_unord_orbs;
            class_mi_cosets[a] += n_cosets;
            if (a != b) class_mi_cosets[b] += n_cosets;
        }
    }

    cout << "================================================================================\n";
    cout << "EXACT 2-MODE MUTUALLY-INTERSECTING PAIR ORBIT SUMMARY (ALL 496 UNORDERED PAIRS)\n";
    cout << "================================================================================\n";
    cout << "Nonzero MI pairs (out of 496)   : " << nonzero_pairs << " (zero pairs killed by 2-mode: " << zero_pairs << ")\n";
    cout << "Grand unordered MI cosets       : " << grand_unord_mi_cosets << "\n";
    cout << "Grand ordered MI cosets         : " << grand_ord_mi_cosets << "\n";
    cout << "Grand ordered MI mon orbits     : " << grand_ord_mi_orbits << "\n";
    cout << "Grand UNORDERED MI mon orbits   : " << grand_unord_mi_orbits << "\n\n";

    cout << "Per-class MI orbit participation:\n";
    int dead_classes = 0;
    for (int i = 0; i < K; i++) {
        if (class_unord_orbits[i] == 0) dead_classes++;
        cout << "  M_" << setw(2) << i << " (|S6|=" << cls[i].num_s6
             << ", |S6^S6c|=" << setw(3) << cls[i].self_comp
             << ", |PAut|=" << setw(3) << cls[i].paut_sz
             << "): unord_orbits=" << setw(8) << class_unord_orbits[i]
             << "  (mi_cosets=" << class_mi_cosets[i] << ")\n";
    }
    cout << "Classes completely killed by 2-mode MI: " << dead_classes << " / 31\n\n";

    cout << "dim W(G_1, G_2) distribution across ALL " << grand_unord_mi_orbits << " unordered MI orbits:\n";
    for (const auto &[dw, cnt] : dim_w_hist) {
        cout << "  dim W = " << dw << ": " << cnt << " unordered orbits\n";
    }

    // Save unordered orbits if <= 2,000,000 orbits!
    if (grand_unord_mi_orbits <= 2000000LL) {
        ofstream fout(dir + "/mi_pair_orbits_unordered.txt");
        assert(fout.good());
        fout << "# Exact unordered MI pair orbit representatives for [12, 6, 6]_5\n";
        fout << "# Total unordered orbits: " << grand_unord_mi_orbits
             << ", ordered orbits: " << grand_ord_mi_orbits
             << ", ordered MI cosets: " << grand_ord_mi_cosets << "\n";
        fout << "# Format: a b p0..p11 orb_sz dim_W\n";
        for (const auto &o : all_unord_orbits) {
            fout << o.a << " " << o.b;
            for (int j = 0; j < 12; j++) fout << " " << o.sig[j];
            fout << " " << o.orb_sz << " " << o.dim_w << "\n";
        }
        cout << "\n[OK] Saved ALL " << all_unord_orbits.size() << " unordered MI pair orbits to "
             << dir << "/mi_pair_orbits_unordered.txt\n";
    } else {
        cout << "\n[NOTE] " << grand_unord_mi_orbits << " orbits > 2M cap; skipping full orbit dump.\n";
    }

    cout << "Total elapsed: "
         << chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count()
         << " ms\n";
    return 0;
}
