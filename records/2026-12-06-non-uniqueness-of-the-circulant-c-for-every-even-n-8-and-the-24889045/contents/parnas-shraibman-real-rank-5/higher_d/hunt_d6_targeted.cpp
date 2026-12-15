#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <numeric>
#include <set>
#include <map>
#include <fstream>
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>

using namespace std;

static int64_t det_exact(int d, const int64_t A[8][8]) {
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

static bool compute_adj_det(int d, const int64_t B[8][8], int64_t adj[8][8], int64_t& det) {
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
        if (del_r != -1) { rmask.erase(rmask.begin() + del_r); changed = true; continue; }
        n = (int)rmask.size();
        vector<uint64_t> cmask(m, 0);
        for (int i = 0; i < n; i++) {
            uint64_t x = rmask[i];
            while (x) { int j = __builtin_ctzll(x); x &= x - 1; cmask[j] |= (1ULL << i); }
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
            uint64_t low = (1ULL << del_c) - 1;
            for (int i = 0; i < n; i++) {
                uint64_t x = rmask[i];
                rmask[i] = (x & low) | ((x >> 1) & ~low);
            }
            m--; changed = true;
        }
    }
}

static int fast_max_rect(const vector<uint64_t>& rmask) {
    vector<uint64_t> cl;
    set<uint64_t> seen;
    for (uint64_t rm : rmask) if (rm && seen.insert(rm).second) cl.push_back(rm);
    size_t head = 0;
    while (head < cl.size() && cl.size() < 2500) {
        uint64_t a = cl[head++];
        for (uint64_t b : rmask) {
            uint64_t c = a & b;
            if (c && seen.insert(c).second) cl.push_back(c);
        }
    }
    int best = 0;
    for (uint64_t cm : cl) {
        int w = __builtin_popcountll(cm);
        int h = 0;
        for (uint64_t rm : rmask) if ((rm & cm) == cm) h++;
        if (w * h > best) best = w * h;
    }
    return best;
}

static int fast_iso_lb(const vector<uint64_t>& rmask, int m, mt19937_64& rng) {
    int n = (int)rmask.size();
    vector<pair<int,int>> ones;
    vector<int> rdeg(n), cdeg(m, 0);
    for (int i = 0; i < n; i++) {
        rdeg[i] = __builtin_popcountll(rmask[i]);
        uint64_t x = rmask[i];
        while (x) { int j = __builtin_ctzll(x); x &= x - 1; cdeg[j]++; ones.push_back({i, j}); }
    }
    int best = 0;
    vector<int> order(ones.size());
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) {
        return rdeg[ones[a].first] + cdeg[ones[a].second] < rdeg[ones[b].first] + cdeg[ones[b].second];
    });
    for (int trial = 0; trial < 6; trial++) {
        if (trial > 0) shuffle(order.begin(), order.end(), rng);
        uint64_t used_r = 0, used_c = 0;
        vector<pair<int,int>> cur;
        for (int idx : order) {
            auto [r, c] = ones[idx];
            if (((used_r >> r) & 1) || ((used_c >> c) & 1)) continue;
            bool ok = true;
            for (auto [ri, ci] : cur) {
                if (((rmask[r] >> ci) & 1) && ((rmask[ri] >> c) & 1)) { ok = false; break; }
            }
            if (ok) { cur.push_back({r, c}); used_r |= (1ULL << r); used_c |= (1ULL << c); }
        }
        if ((int)cur.size() > best) best = (int)cur.size();
    }
    return best;
}

struct B6 { int64_t a[8][8]; };

mutex g_mtx;
set<tuple<int,int,int,int,int>> g_seen_sig;
ofstream g_out;
atomic<int> g_checked{0}, g_best_min_dim{0}, g_best_alb{0}, g_best_iso{0}, g_saved{0}, g_max_det_seen{0};

void eval_basis(const int64_t B[8][8], mt19937_64& rng, int node_cap = 3000) {
    const int d = 6, N = 63;
    int64_t adj[8][8], det;
    if (!compute_adj_det(d, B, adj, det)) return;
    g_checked++;
    int adet = (int)abs(det);
    if (adet > g_max_det_seen.load()) g_max_det_seen.store(adet);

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
    uint64_t row_adj[63], row_one[63];
    for (int r = 1; r <= N; r++) {
        uint64_t m_ok = 0, m_1 = 0;
        for (int c = 1; c <= N; c++) {
            int64_t val = 0;
            for (int b = 0; b < d; b++) if ((c >> b) & 1) val += r_adj[r - 1][b];
            if (val == 0) m_ok |= (1ULL << (c - 1));
            else if (val == det) { m_ok |= (1ULL << (c - 1)); m_1 |= (1ULL << (c - 1)); }
        }
        row_adj[r - 1] = m_ok;
        row_one[r - 1] = m_1;
    }

    vector<int> extra_r;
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
            if (md > g_best_min_dim.load()) {
                lock_guard<mutex> lk(g_mtx);
                if (md > g_best_min_dim.load()) {
                    g_best_min_dim.store(md);
                    cout << "[NEW MAX min(n,m)=" << md << "] " << nr << "x" << nc << " det=" << det << endl;
                }
            }
            int col_map[64], cm_orig = 0;
            uint64_t tmpC = cur_C;
            while (tmpC) { col_map[cm_orig++] = __builtin_ctzll(tmpC); tmpC &= tmpC - 1; }
            vector<uint64_t> rmask;
            rmask.reserve(nr);
            uint64_t tmpR = closed_R;
            while (tmpR) {
                int r = __builtin_ctzll(tmpR); tmpR &= tmpR - 1;
                uint64_t mrow = 0, ones_r = row_one[r];
                for (int j = 0; j < cm_orig; j++) if ((ones_r >> col_map[j]) & 1) mrow |= (1ULL << j);
                rmask.push_back(mrow);
            }
            int iso = fast_iso_lb(rmask, cm_orig, rng);
            if (iso >= 11) {
                lock_guard<mutex> lk(g_mtx);
                g_best_iso.store(max(g_best_iso.load(), iso));
                cout << "  *** JACKPOT ISO >= 11: iso_lb=" << iso << " size=" << nr << "x" << cm_orig << " det=" << det << " ***" << endl;
                g_saved++;
                g_out << "ISO " << nr << " " << cm_orig << " det=" << det << " iso_lb=" << iso << "\n";
                for (auto x : rmask) { for (int j = 0; j < cm_orig; j++) g_out << ((x >> j) & 1); g_out << "\n"; }
                g_out.flush();
            }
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
                if (alb >= 11 || (cmd >= 13 && alb >= 10) || (cmd >= 14 && alb >= 9)) {
                    lock_guard<mutex> lk(g_mtx);
                    if (alb > g_best_alb.load()) g_best_alb.store(alb);
                    auto sig = make_tuple(min(cn, cm), max(cn, cm), ones, area, adet);
                    if (g_seen_sig.insert(sig).second) {
                        g_saved++;
                        cout << "  HIT CORE " << cn << "x" << cm << " (from " << nr << "x" << nc
                             << " det=" << det << "): ones=" << ones << " max_r=" << area << " alb=" << alb << " iso=" << iso << endl;
                        g_out << "CORE " << cn << " " << cm << " det=" << det << " ones=" << ones
                              << " max_r=" << area << " alb=" << alb << " iso=" << iso << "\n";
                        for (auto x : core) { for (int j = 0; j < cm; j++) g_out << ((x >> j) & 1); g_out << "\n"; }
                        g_out.flush();
                    }
                }
            }
        }
        int rem = 0;
        for (int k = idx; k < (int)extra_r.size(); k++) if (!((closed_R >> extra_r[k]) & 1)) rem++;
        if (nr + rem < 11) return;
        for (int k = idx; k < (int)extra_r.size(); k++) {
            int r = extra_r[k];
            if ((closed_R >> r) & 1) continue;
            uint64_t next_C = cur_C & row_adj[r];
            if (__builtin_popcountll(next_C) >= 11) self(self, k + 1, closed_R | (1ULL << r), next_C);
        }
    };
    dfs(dfs, 0, basis_r, (1ULL << 63) - 1);
}

int main() {
    g_out.open("./higher_d/results/d6_targeted_hits.txt");
    vector<B6> seeds;

    // 1. ALL 6x6 extensions of M_10's 5x5 basis B_5 = C_5(2) (5-cycle of weight-2 rows: det=2)!
    int B5[5][5] = {
        {1,1,0,0,0},
        {0,1,1,0,0},
        {0,0,1,1,0},
        {0,0,0,1,1},
        {1,0,0,0,1}
    };
    for (int r6 = 1; r6 < 32; r6++) {
        for (int c6 = 1; c6 < 64; c6++) {
            B6 b{};
            for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) b.a[i][j] = B5[i][j];
            for (int j = 0; j < 5; j++) b.a[5][j] = (r6 >> j) & 1;
            for (int i = 0; i < 6; i++) b.a[i][5] = (c6 >> i) & 1;
            seeds.push_back(b);
        }
    }

    // 2. ALL 6x6 extensions of a second 5x5 basis of M_10 (containing complement cols, det=2)
    int B5b[5][5] = {
        {1,1,0,0,0},
        {1,0,1,0,0},
        {1,0,0,1,0},
        {0,1,1,0,0},
        {0,0,0,1,1}
    };
    for (int r6 = 1; r6 < 32; r6++) {
        for (int c6 = 1; c6 < 64; c6++) {
            B6 b{};
            for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) b.a[i][j] = B5b[i][j];
            for (int j = 0; j < 5; j++) b.a[5][j] = (r6 >> j) & 1;
            for (int i = 0; i < 6; i++) b.a[i][5] = (c6 >> i) & 1;
            seeds.push_back(b);
        }
    }

    // 3. ALL 6x6 extensions of a 5x5 det=5 basis (Hadamard-derived!)
    int B5_det5[5][5] = {
        {0,1,1,1,1},
        {1,0,1,1,0},
        {1,1,0,0,1},
        {1,1,0,1,0},
        {1,0,1,0,1}
    };
    for (int r6 = 1; r6 < 32; r6++) {
        for (int c6 = 1; c6 < 64; c6++) {
            B6 b{};
            for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) b.a[i][j] = B5_det5[i][j];
            for (int j = 0; j < 5; j++) b.a[5][j] = (r6 >> j) & 1;
            for (int i = 0; i < 6; i++) b.a[i][5] = (c6 >> i) & 1;
            seeds.push_back(b);
        }
    }

    // 4. High-determinant 6x6 bases (|det| >= 4, up to max det 9!) via hill climbing & random sampling
    mt19937_64 rng0(424242);
    for (int t = 0; t < 25000; t++) {
        B6 b{};
        for (int i = 0; i < 6; i++)
            for (int j = 0; j < 6; j++)
                b.a[i][j] = (rng0() & 1);
        int64_t d0 = abs(det_exact(6, b.a));
        // Hill-climb to maximize |det|!
        for (int step = 0; step < 30; step++) {
            int r = rng0() % 6, c = rng0() % 6;
            b.a[r][c] ^= 1;
            int64_t d1 = abs(det_exact(6, b.a));
            if (d1 >= d0) d0 = d1;
            else b.a[r][c] ^= 1;
            if (d0 >= 5 && (rng0() % 3 == 0)) break;
        }
        if (d0 >= 4) seeds.push_back(b);
    }

    // 5. All 1-bit and 2-bit mutations of Delta(6,3), Delta(6,2), C_10, M(T*_5) bases!
    int B_d63[6][6] = {
        {1,1,1,0,0,0},
        {0,1,1,1,0,0},
        {0,0,1,1,1,0},
        {0,0,0,1,1,1},
        {1,0,0,0,1,1},
        {1,0,1,0,1,0}
    };
    int B_d62[6][6] = {
        {1,1,0,0,0,0},
        {0,1,1,0,0,0},
        {0,0,1,1,0,0},
        {0,0,0,1,1,0},
        {0,0,0,0,1,1},
        {1,0,1,0,0,0}
    };
    int B_c10[6][6] = {
        {1,1,1,1,1,0},
        {0,1,1,1,1,1},
        {0,0,1,1,1,1},
        {0,0,0,1,1,1},
        {0,0,0,0,1,1},
        {1,0,0,0,0,1}
    };
    for (auto* src : {B_d63, B_d62, B_c10}) {
        B6 base{};
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) base.a[i][j] = src[i][j];
        seeds.push_back(base);
        for (int p1 = 0; p1 < 36; p1++) {
            B6 m1 = base; m1.a[p1/6][p1%6] ^= 1;
            seeds.push_back(m1);
            for (int p2 = p1 + 1; p2 < 36; p2++) {
                B6 m2 = m1; m2.a[p2/6][p2%6] ^= 1;
                seeds.push_back(m2);
            }
        }
    }

    cout << "Total targeted 6x6 seed bases: " << seeds.size() << endl;
    auto t0 = chrono::steady_clock::now();
    int n_threads = 14;
    atomic<size_t> next_i{0};
    vector<thread> ths;
    for (int tid = 0; tid < n_threads; tid++) {
        ths.emplace_back([&, tid]() {
            mt19937_64 rng(777777ULL * (tid + 1));
            while (true) {
                size_t i = next_i.fetch_add(16);
                if (i >= seeds.size()) break;
                size_t end = min(i + 16, seeds.size());
                for (size_t k = i; k < end; k++) {
                    eval_basis(seeds[k].a, rng, 2500);
                }
            }
        });
    }
    for (auto& th : ths) th.join();
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "DONE targeted d=6 hunt! Checked " << g_checked.load() << " nonsing bases in " << sec << "s.\n"
         << "  max_|det|=" << g_max_det_seen.load()
         << "  best_min_dim=" << g_best_min_dim.load()
         << "  best_alb=" << g_best_alb.load()
         << "  best_iso=" << g_best_iso.load()
         << "  saved=" << g_saved.load() << endl;
    return 0;
}
