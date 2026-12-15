#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <numeric>
#include <set>
#include <map>
#include <fstream>
#include <sstream>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>

using namespace std;

static int64_t det_exact(int d, int64_t A[8][8]) {
    int64_t M[8][8];
    for (int i = 0; i < d; i++)
        for (int j = 0; j < d; j++) M[i][j] = A[i][j];
    int64_t prev = 1;
    int sign = 1;
    for (int k = 0; k < d; k++) {
        int piv = -1;
        for (int i = k; i < d; i++) if (M[i][k] != 0) { piv = i; break; }
        if (piv == -1) return 0;
        if (piv != k) {
            for (int j = k; j < d; j++) swap(M[k][j], M[piv][j]);
            sign = -sign;
        }
        for (int i = k + 1; i < d; i++) {
            for (int j = k + 1; j < d; j++) {
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev;
            }
            M[i][k] = 0;
        }
        prev = M[k][k];
    }
    return sign * M[d - 1][d - 1];
}

static bool compute_adj_det(int d, int64_t B[8][8], int64_t adj[8][8], int64_t& det) {
    det = det_exact(d, B);
    if (det == 0) return false;
    int64_t sub[8][8];
    for (int i = 0; i < d; i++) {
        for (int j = 0; j < d; j++) {
            int ri = 0;
            for (int r = 0; r < d; r++) {
                if (r == i) continue;
                int ci = 0;
                for (int c = 0; c < d; c++) {
                    if (c == j) continue;
                    sub[ri][ci++] = B[r][c];
                }
                ri++;
            }
            int64_t cof = det_exact(d - 1, sub);
            if ((i + j) & 1) cof = -cof;
            adj[j][i] = cof;
        }
    }
    return true;
}

// Fast greedy + randomized greedy isolation set lower bound on bitmatrix
static int fast_iso_lb(const vector<uint64_t>& rmask, int m, mt19937_64& rng) {
    int n = (int)rmask.size();
    vector<pair<int,int>> ones;
    vector<int> rdeg(n), cdeg(m, 0);
    for (int i = 0; i < n; i++) {
        rdeg[i] = __builtin_popcountll(rmask[i]);
        uint64_t x = rmask[i];
        while (x) {
            int j = __builtin_ctzll(x);
            x &= x - 1;
            cdeg[j]++;
            ones.push_back({i, j});
        }
    }
    int best = 0;
    // Try degree-sorted + 5 random orders
    vector<int> order(ones.size());
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) {
        return rdeg[ones[a].first] + cdeg[ones[a].second] < rdeg[ones[b].first] + cdeg[ones[b].second];
    });
    for (int trial = 0; trial < 4; trial++) {
        if (trial > 0) shuffle(order.begin(), order.end(), rng);
        uint64_t used_r = 0, used_c = 0;
        vector<pair<int,int>> cur;
        for (int idx : order) {
            auto [r, c] = ones[idx];
            if ((used_r >> r) & 1) continue;
            if ((used_c >> c) & 1) continue;
            bool ok = true;
            for (auto [ri, ci] : cur) {
                if (((rmask[r] >> ci) & 1) && ((rmask[ri] >> c) & 1)) {
                    ok = false; break;
                }
            }
            if (ok) {
                cur.push_back({r, c});
                used_r |= (1ULL << r);
                used_c |= (1ULL << c);
            }
        }
        if ((int)cur.size() > best) best = (int)cur.size();
    }
    return best;
}

// Fast strip 2-sums using bitmasks
static void strip_2sums(vector<uint64_t>& rmask, int& m) {
    bool changed = true;
    while (changed) {
        changed = false;
        int n = (int)rmask.size();
        int del_r = -1;
        for (int k = 0; k < n && del_r == -1; k++) {
            uint64_t rk = rmask[k];
            for (int i = 0; i < n && del_r == -1; i++) {
                if (i == k || (rmask[i] & ~rk)) continue;
                uint64_t need = rk ^ rmask[i];
                for (int j = i + 1; j < n; j++) {
                    if (j != k && rmask[j] == need) { del_r = k; break; }
                }
            }
        }
        if (del_r != -1) {
            rmask.erase(rmask.begin() + del_r);
            changed = true;
            continue;
        }
        // Build col masks
        n = (int)rmask.size();
        vector<uint64_t> cmask(m, 0);
        for (int i = 0; i < n; i++) {
            uint64_t x = rmask[i];
            while (x) {
                int j = __builtin_ctzll(x);
                x &= x - 1;
                cmask[j] |= (1ULL << i);
            }
        }
        int del_c = -1;
        for (int k = 0; k < m && del_c == -1; k++) {
            uint64_t ck = cmask[k];
            for (int i = 0; i < m && del_c == -1; i++) {
                if (i == k || (cmask[i] & ~ck)) continue;
                uint64_t need = ck ^ cmask[i];
                for (int j = i + 1; j < m; j++) {
                    if (j != k && cmask[j] == need) { del_c = k; break; }
                }
            }
        }
        if (del_c != -1) {
            uint64_t low_mask = (1ULL << del_c) - 1;
            for (int i = 0; i < n; i++) {
                uint64_t x = rmask[i];
                rmask[i] = (x & low_mask) | ((x >> 1) & ~low_mask);
            }
            m--;
            changed = true;
        }
    }
}

// Fast exact max_rect_area (skip if closures > 4000)
static int fast_max_rect(const vector<uint64_t>& rmask) {
    vector<uint64_t> closures;
    closures.reserve(512);
    // Use small open-addressing or sorted vector? Just unordered-like via linear check? No, small set!
    set<uint64_t> seen;
    for (uint64_t rm : rmask) {
        if (rm && seen.insert(rm).second) closures.push_back(rm);
    }
    size_t head = 0;
    while (head < closures.size() && closures.size() < 2000) {
        uint64_t a = closures[head++];
        for (uint64_t b : rmask) {
            uint64_t c = a & b;
            if (c && seen.insert(c).second) closures.push_back(c);
        }
    }
    int best = 0;
    for (uint64_t cm : closures) {
        int w = __builtin_popcountll(cm);
        int h = 0;
        for (uint64_t rm : rmask) if ((rm & cm) == cm) h++;
        if (w * h > best) best = w * h;
    }
    return best;
}

struct Hit {
    int cn, cm, orig_n, orig_m, det, ones, max_rect, area_lb, iso_lb;
    vector<uint64_t> rmask;
};

mutex g_mtx;
set<tuple<int,int,int,int,int>> g_seen_sig;
ofstream g_out;
atomic<int> g_best_min_dim{0};
atomic<int> g_best_core_dim{0};
atomic<int> g_best_area_lb{0};
atomic<int> g_best_iso{0};
atomic<int> g_saved{0};
atomic<int> g_checked{0};
atomic<int> g_max_prod{0};

void process_basis(int64_t B[8][8], mt19937_64& rng, int node_cap) {
    const int d = 6;
    const int N = 63;
    int64_t adj[8][8], det;
    if (!compute_adj_det(d, B, adj, det)) return;
    g_checked++;

    uint64_t basis_r = 0;
    for (int i = 0; i < d; i++) {
        int rm = 0;
        for (int j = 0; j < d; j++) if (B[i][j]) rm |= (1 << j);
        basis_r |= (1ULL << (rm - 1));
    }

    int64_t r_adj[63][6];
    for (int r = 1; r <= N; r++) {
        for (int b = 0; b < d; b++) {
            int64_t s = 0;
            for (int a = 0; a < d; a++) if ((r >> a) & 1) s += adj[a][b];
            r_adj[r - 1][b] = s;
        }
    }
    uint64_t row_adj[63];
    uint64_t row_one[63]; // bit c-1 is 1 iff val == det
    for (int r = 1; r <= N; r++) {
        uint64_t m_ok = 0, m_1 = 0;
        for (int c = 1; c <= N; c++) {
            int64_t val = 0;
            for (int b = 0; b < d; b++) if ((c >> b) & 1) val += r_adj[r - 1][b];
            if (val == 0) {
                m_ok |= (1ULL << (c - 1));
            } else if (val == det) {
                m_ok |= (1ULL << (c - 1));
                m_1 |= (1ULL << (c - 1));
            }
        }
        row_adj[r - 1] = m_ok;
        row_one[r - 1] = m_1;
    }

    vector<int> extra_r;
    extra_r.reserve(57);
    for (int r = 0; r < N; r++) {
        if ((basis_r >> r) & 1) continue;
        if (__builtin_popcountll(row_adj[r]) >= 11) extra_r.push_back(r);
    }
    if ((int)extra_r.size() + d < 11) return;
    sort(extra_r.begin(), extra_r.end(), [&](int a, int b) {
        return __builtin_popcountll(row_adj[a]) > __builtin_popcountll(row_adj[b]);
    });

    int nodes = 0;
    auto dfs = [&](auto& self, int idx, uint64_t cur_R, uint64_t cur_C) -> void {
        if (++nodes > node_cap) return;
        int nc = __builtin_popcountll(cur_C);
        if (nc < 11) return;

        // Closure
        uint64_t closed_R = cur_R;
        for (int k = idx; k < (int)extra_r.size(); k++) {
            int r = extra_r[k];
            if ((row_adj[r] & cur_C) == cur_C) closed_R |= (1ULL << r);
        }
        for (int k = 0; k < idx; k++) {
            int r = extra_r[k];
            if (!((cur_R >> r) & 1) && (row_adj[r] & cur_C) == cur_C) return;
        }
        int nr = __builtin_popcountll(closed_R);
        if (nr >= 11 && nc >= 11) {
            int md = min(nr, nc);
            int prod = (nr + 1) * (nc + 1);
            if (md > g_best_min_dim.load()) {
                lock_guard<mutex> lk(g_mtx);
                if (md > g_best_min_dim.load()) {
                    g_best_min_dim.store(md);
                    cout << "[MAX min(n,m)=" << md << "] " << nr << "x" << nc
                         << " (n+1)(m+1)=" << prod << " det=" << det << endl;
                }
            }
            if (prod > g_max_prod.load()) {
                lock_guard<mutex> lk(g_mtx);
                if (prod > g_max_prod.load()) {
                    g_max_prod.store(prod);
                    cout << "[MAX (n+1)(m+1)=" << prod << "] " << nr << "x" << nc
                         << " det=" << det << endl;
                }
            }
            // Extract compressed bitmatrix
            int col_map[64];
            int cm_orig = 0;
            uint64_t tmpC = cur_C;
            while (tmpC) {
                int c = __builtin_ctzll(tmpC);
                tmpC &= tmpC - 1;
                col_map[cm_orig++] = c;
            }
            vector<uint64_t> rmask;
            rmask.reserve(nr);
            uint64_t tmpR = closed_R;
            while (tmpR) {
                int r = __builtin_ctzll(tmpR);
                tmpR &= tmpR - 1;
                uint64_t mrow = 0;
                uint64_t ones_r = row_one[r];
                for (int j = 0; j < cm_orig; j++) {
                    if ((ones_r >> col_map[j]) & 1) mrow |= (1ULL << j);
                }
                rmask.push_back(mrow);
            }

            // Check isolation on full maximal biclique if min >= 11
            int iso = fast_iso_lb(rmask, cm_orig, rng);
            if (iso >= 10 || iso > g_best_iso.load()) {
                lock_guard<mutex> lk(g_mtx);
                if (iso > g_best_iso.load()) {
                    g_best_iso.store(iso);
                    cout << "  *** [NEW MAX ISO LB=" << iso << "] size=" << nr << "x" << nc
                         << " det=" << det << " ***" << endl;
                }
                if (iso >= 10) {
                    int ones = 0;
                    for (auto x : rmask) ones += __builtin_popcountll(x);
                    auto sig = make_tuple(nr, cm_orig, ones, iso, 999);
                    if (g_seen_sig.insert(sig).second) {
                        g_saved++;
                        g_out << "ISO " << nr << " " << cm_orig << " det=" << det << " iso_lb=" << iso << " ones=" << ones << "\n";
                        for (auto x : rmask) {
                            for (int j = 0; j < cm_orig; j++) g_out << ((x >> j) & 1);
                            g_out << "\n";
                        }
                        g_out.flush();
                    }
                }
            }

            // Strip 2-sums to get 2-sum-free core
            vector<uint64_t> core = rmask;
            int cm = cm_orig;
            strip_2sums(core, cm);
            int cn = (int)core.size();
            int cmd = min(cn, cm);
            if (cmd >= 12) {
                int ones = 0;
                for (auto x : core) ones += __builtin_popcountll(x);
                int area = fast_max_rect(core);
                int alb = area > 0 ? (ones + area - 1) / area : 0;
                int iso_c = fast_iso_lb(core, cm, rng);
                bool interesting = (cmd >= 13) || (alb >= 10) || (iso_c >= 10) || (cmd > g_best_core_dim.load()) || (alb > g_best_area_lb.load());
                if (interesting) {
                    lock_guard<mutex> lk(g_mtx);
                    if (cmd > g_best_core_dim.load()) g_best_core_dim.store(cmd);
                    if (alb > g_best_area_lb.load()) g_best_area_lb.store(alb);
                    auto sig = make_tuple(min(cn, cm), max(cn, cm), ones, area, iso_c);
                    if (g_seen_sig.insert(sig).second) {
                        g_saved++;
                        if (alb >= 10 || cmd >= 14 || iso_c >= 10) {
                            cout << "  CORE " << cn << "x" << cm << " (from " << nr << "x" << nc
                                 << " det=" << det << "): ones=" << ones << " max_rect=" << area
                                 << " area_LB=" << alb << " iso_lb=" << iso_c << endl;
                        }
                        g_out << "CORE " << cn << " " << cm << " det=" << det << " ones=" << ones
                              << " max_rect=" << area << " area_LB=" << alb << " iso_lb=" << iso_c << "\n";
                        for (auto x : core) {
                            for (int j = 0; j < cm; j++) g_out << ((x >> j) & 1);
                            g_out << "\n";
                        }
                        g_out.flush();
                    }
                }
            }
        }

        // Branch
        int rem = 0;
        for (int k = idx; k < (int)extra_r.size(); k++) {
            if (!((closed_R >> extra_r[k]) & 1)) rem++;
        }
        if (nr + rem < 11) return;
        for (int k = idx; k < (int)extra_r.size(); k++) {
            int r = extra_r[k];
            if ((closed_R >> r) & 1) continue;
            uint64_t next_C = cur_C & row_adj[r];
            if (__builtin_popcountll(next_C) >= 11) {
                self(self, k + 1, closed_R | (1ULL << r), next_C);
            }
        }
    };

    uint64_t init_C = (1ULL << 63) - 1;
    dfs(dfs, 0, basis_r, init_C);
}

int main(int argc, char** argv) {
    int n_threads = 14;
    int per_thread = 12000;
    if (argc > 1) per_thread = atoi(argv[1]);

    g_out.open("./higher_d/results/d6_hunt_hits.txt");
    auto t0 = chrono::steady_clock::now();

    vector<thread> threads;
    for (int tid = 0; tid < n_threads; tid++) {
        threads.emplace_back([tid, per_thread]() {
            mt19937_64 rng(9999991ULL * (tid + 1) + 20261206ULL);
            uniform_real_distribution<double> uni(0.0, 1.0);
            int64_t B[8][8];
            for (int it = 0; it < per_thread; it++) {
                // Mix of random densities, regular/near-regular, and circulant/Hadamard perturbations
                int mode = it % 5;
                if (mode < 3) {
                    double p = 0.25 + 0.50 * ((it / 5) % 11) / 10.0;
                    for (int i = 0; i < 6; i++)
                        for (int j = 0; j < 6; j++)
                            B[i][j] = (uni(rng) < p) ? 1 : 0;
                } else if (mode == 3) {
                    // Weight-3 or weight-4 rows (like Delta(6,3), skew-Hadamard, high det!)
                    int w = (it & 1) ? 3 : 4;
                    int perm[6] = {0,1,2,3,4,5};
                    for (int i = 0; i < 6; i++) {
                        shuffle(perm, perm + 6, rng);
                        for (int j = 0; j < 6; j++) B[i][j] = 0;
                        for (int k = 0; k < w; k++) B[i][perm[k]] = 1;
                    }
                } else {
                    // Weight-2 / weight-3 mixed (like Delta(6,2) + extras)
                    int perm[6] = {0,1,2,3,4,5};
                    for (int i = 0; i < 6; i++) {
                        int w = 2 + (rng() % 3);
                        shuffle(perm, perm + 6, rng);
                        for (int j = 0; j < 6; j++) B[i][j] = 0;
                        for (int k = 0; k < w; k++) B[i][perm[k]] = 1;
                    }
                }
                process_basis(B, rng, 1500);
            }
        });
    }
    for (auto& th : threads) th.join();

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "\nDONE! Checked " << g_checked.load() << " nonsingular 6x6 bases in " << sec << "s.\n"
         << "  best_min_dim=" << g_best_min_dim.load()
         << "  max_(n+1)(m+1)=" << g_max_prod.load()
         << "  best_core_dim=" << g_best_core_dim.load()
         << "  best_area_lb=" << g_best_area_lb.load()
         << "  best_iso_lb=" << g_best_iso.load()
         << "  saved=" << g_saved.load() << endl;
    return 0;
}
