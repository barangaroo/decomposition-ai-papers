#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <numeric>
#include <set>
#include <map>
#include <fstream>
#include <cmath>
#include <chrono>

using namespace std;

// Exact integer Bareiss determinant & adjugate for small d x d (d <= 8)
static int64_t det_exact(vector<vector<int64_t>> A) {
    int n = (int)A.size();
    int64_t prev = 1;
    int sign = 1;
    for (int k = 0; k < n; k++) {
        int piv = -1;
        for (int i = k; i < n; i++) {
            if (A[i][k] != 0) { piv = i; break; }
        }
        if (piv == -1) return 0;
        if (piv != k) {
            swap(A[k], A[piv]);
            sign = -sign;
        }
        for (int i = k + 1; i < n; i++) {
            for (int j = k + 1; j < n; j++) {
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) / prev;
            }
            A[i][k] = 0;
        }
        prev = A[k][k];
    }
    return sign * A[n - 1][n - 1];
}

static bool compute_adj_det(const vector<vector<int64_t>>& B, vector<vector<int64_t>>& adj, int64_t& det) {
    int d = (int)B.size();
    det = det_exact(B);
    if (det == 0) return false;
    adj.assign(d, vector<int64_t>(d, 0));
    vector<vector<int64_t>> sub(d - 1, vector<int64_t>(d - 1));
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
            int64_t cof = det_exact(sub);
            if ((i + j) & 1) cof = -cof;
            adj[j][i] = cof; // transpose for adjugate
        }
    }
    return true;
}

// For d = 6, V = 1..63 (63 nonzero vectors in {0,1}^6).
// Bitmask fits in uint64_t!
struct Candidate {
    int rows, cols;
    int ones;
    int max_rect;
    int area_lb;
    int no_2sum_rows, no_2sum_cols;
    vector<vector<int>> M;
};

// Build full matrix M from basis B, adj, det, and row/col masks (in 1..63)
vector<vector<int>> build_matrix(int d, const vector<vector<int64_t>>& adj, int64_t det,
                                 const vector<int>& R, const vector<int>& C) {
    int nr = (int)R.size(), nc = (int)C.size();
    vector<vector<int>> M(nr, vector<int>(nc, 0));
    for (int i = 0; i < nr; i++) {
        int rm = R[i];
        int64_t tmp[8] = {0};
        for (int a = 0; a < d; a++) {
            if ((rm >> a) & 1) {
                for (int b = 0; b < d; b++) tmp[b] += adj[a][b];
            }
        }
        for (int j = 0; j < nc; j++) {
            int cm = C[j];
            int64_t val = 0;
            for (int b = 0; b < d; b++) {
                if ((cm >> b) & 1) val += tmp[b];
            }
            M[i][j] = (val == det) ? 1 : 0;
        }
    }
    return M;
}

// Strip additive triples (2-sum rows/cols) greedily to get core without 2-sums!
// Wait: removing r3 = r1 + r2 preserves R_real and R_bin!
// Better: count how many rows/cols survive after removing all c3 = c1 + c2.
void strip_2sums(vector<vector<int>>& M) {
    bool changed = true;
    while (changed) {
        changed = false;
        int n = (int)M.size(), m = (int)M[0].size();
        // Check rows
        vector<uint64_t> rmask(n, 0);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < m; j++)
                if (M[i][j]) rmask[i] |= (1ULL << j);
        int del_r = -1;
        for (int k = 0; k < n && del_r == -1; k++) {
            for (int i = 0; i < n && del_r == -1; i++) {
                if (i == k || (rmask[i] & ~rmask[k])) continue;
                uint64_t need = rmask[k] ^ rmask[i];
                for (int j = i + 1; j < n; j++) {
                    if (j != k && rmask[j] == need) { del_r = k; break; }
                }
            }
        }
        if (del_r != -1) {
            M.erase(M.begin() + del_r);
            changed = true;
            continue;
        }
        // Check cols
        n = (int)M.size();
        vector<uint64_t> cmask(m, 0);
        for (int j = 0; j < m; j++)
            for (int i = 0; i < n; i++)
                if (M[i][j]) cmask[j] |= (1ULL << i);
        int del_c = -1;
        for (int k = 0; k < m && del_c == -1; k++) {
            for (int i = 0; i < m && del_c == -1; i++) {
                if (i == k || (cmask[i] & ~cmask[k])) continue;
                uint64_t need = cmask[k] ^ cmask[i];
                for (int j = i + 1; j < m; j++) {
                    if (j != k && cmask[j] == need) { del_c = k; break; }
                }
            }
        }
        if (del_c != -1) {
            for (int i = 0; i < n; i++) M[i].erase(M[i].begin() + del_c);
            changed = true;
        }
    }
}

// Fast max all-1 rectangle area (exact via closure)
int max_rect_area(const vector<vector<int>>& M) {
    int n = (int)M.size(), m = (int)M[0].size();
    vector<uint64_t> rmask(n, 0);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < m; j++)
            if (M[i][j]) rmask[i] |= (1ULL << j);
    set<uint64_t> closures;
    vector<uint64_t> q;
    for (uint64_t rm : rmask) {
        if (rm && closures.insert(rm).second) q.push_back(rm);
    }
    size_t head = 0;
    while (head < q.size() && closures.size() < 20000) {
        uint64_t a = q[head++];
        for (uint64_t b : rmask) {
            uint64_t c = a & b;
            if (c && closures.insert(c).second) q.push_back(c);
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

int main() {
    const int d = 6;
    const int N = (1 << d) - 1; // 63
    mt19937_64 rng(20261206);

    int best_min_dim = 0;
    int best_core_min_dim = 0;
    int best_area_lb = 0;
    vector<vector<int>> saved_best;
    set<tuple<int,int,int,int>> seen_sig;

    ofstream out("./higher_d/results/d6_candidates.txt");

    // Generate structured + random 6x6 nonsingular {0,1} bases B
    // Bias density across p in [0.25, 0.75] and also include extensions of Delta(5,2), C_8, Hadamard-like, etc.
    vector<vector<vector<int64_t>>> bases;
    // 1. Random bases across densities
    for (int t = 0; t < 40000; t++) {
        double p = 0.25 + 0.50 * (t % 11) / 10.0;
        uniform_real_distribution<double> dist(0.0, 1.0);
        vector<vector<int64_t>> B(d, vector<int64_t>(d, 0));
        for (int i = 0; i < d; i++)
            for (int j = 0; j < d; j++)
                B[i][j] = (dist(rng) < p) ? 1 : 0;
        bases.push_back(B);
    }

    int nonsing = 0;
    int total_big = 0;

    auto t0 = chrono::steady_clock::now();
    for (size_t bi = 0; bi < bases.size(); bi++) {
        const auto& B = bases[bi];
        vector<vector<int64_t>> adj;
        int64_t det;
        if (!compute_adj_det(B, adj, det)) continue;
        nonsing++;

        // Identify basis row masks and basis col masks
        uint64_t basis_r_mask = 0, basis_c_mask = 0;
        vector<int> brow(d), bcol(d);
        for (int i = 0; i < d; i++) {
            int rm = 0, cm = 0;
            for (int j = 0; j < d; j++) {
                if (B[i][j]) rm |= (1 << j);
                if (B[j][i]) cm |= (1 << j);
            }
            brow[i] = rm;
            bcol[i] = cm;
            basis_r_mask |= (1ULL << (rm - 1));
            basis_c_mask |= (1ULL << (cm - 1));
        }

        // Precompute G(B): for r in 1..63, bitmask of compatible c in 1..63
        // Note: every row r in a biclique containing basis_c must be compatible with ALL basis_c!
        // Wait: by definition r^T adj(B) c = (r_k)*det for basis col k, which is ALREADY in {0, det} since r in {0,1}^d!
        // So EVERY r in 1..63 is automatically compatible with basis_c, and EVERY c in 1..63 with basis_r!
        uint64_t row_adj[63];
        int64_t r_adj_B[63][6];
        for (int r = 1; r <= N; r++) {
            for (int b = 0; b < d; b++) {
                int64_t s = 0;
                for (int a = 0; a < d; a++) if ((r >> a) & 1) s += adj[a][b];
                r_adj_B[r - 1][b] = s;
            }
        }
        int total_edges = 0;
        for (int r = 1; r <= N; r++) {
            uint64_t mask = 0;
            for (int c = 1; c <= N; c++) {
                int64_t val = 0;
                for (int b = 0; b < d; b++) if ((c >> b) & 1) val += r_adj_B[r - 1][b];
                if (val == 0 || val == det) {
                    mask |= (1ULL << (c - 1));
                    total_edges++;
                }
            }
            row_adj[r - 1] = mask;
        }
        // Quick filter: only explore G(B) if it has enough edges/degrees to support min(R,C) >= 12
        uint64_t cand_r = 0;
        for (int r = 0; r < N; r++) {
            if ((basis_r_mask >> r) & 1) continue;
            if (__builtin_popcountll(row_adj[r]) >= 12) cand_r |= (1ULL << r);
        }
        if (__builtin_popcountll(cand_r) + d < 12) continue;

        // Enumerate maximal bicliques (R, C) containing basis_r_mask and basis_c_mask
        // with |R| >= 12 and |C| >= 12 using simple Bron-Kerbosch-like intersection DFS on rows!
        vector<int> extra_r;
        for (int r = 0; r < N; r++) if ((cand_r >> r) & 1) extra_r.push_back(r);
        // Sort extra_r by descending degree
        sort(extra_r.begin(), extra_r.end(), [&](int a, int b){
            return __builtin_popcountll(row_adj[a]) > __builtin_popcountll(row_adj[b]);
        });

        int dfs_nodes = 0;
        auto dfs = [&](auto& self, int idx, uint64_t cur_R, uint64_t cur_C) -> void {
            if (++dfs_nodes > 5000) return;
            int nc = __builtin_popcountll(cur_C);
            if (nc < 12) return;
            // Closure: add all remaining rows whose row_adj contains cur_C
            uint64_t closed_R = cur_R;
            for (int k = idx; k < (int)extra_r.size(); k++) {
                int r = extra_r[k];
                if ((row_adj[r] & cur_C) == cur_C) closed_R |= (1ULL << r);
            }
            // Also check earlier rows not in cur_R for maximality
            for (int k = 0; k < idx; k++) {
                int r = extra_r[k];
                if (!((cur_R >> r) & 1) && (row_adj[r] & cur_C) == cur_C) return; // already explored
            }
            int nr = __builtin_popcountll(closed_R);
            if (nr >= 12 && nc >= 12) {
                int md = min(nr, nc);
                if (md > best_min_dim) {
                    best_min_dim = md;
                    cout << "[New max min(n,m)=" << md << "] size=" << nr << "x" << nc
                         << " det=" << det << " (bi=" << bi << ")" << endl;
                }
                // Build matrix and check core after stripping 2-sums!
                vector<int> Rv, Cv;
                for (int r = 0; r < N; r++) if ((closed_R >> r) & 1) Rv.push_back(r + 1);
                for (int c = 0; c < N; c++) if ((cur_C >> c) & 1) Cv.push_back(c + 1);
                auto M = build_matrix(d, adj, det, Rv, Cv);
                auto Mcore = M;
                strip_2sums(Mcore);
                int cn = (int)Mcore.size(), cm = Mcore.empty() ? 0 : (int)Mcore[0].size();
                int cmd = min(cn, cm);
                if (cmd >= 12) {
                    int ones = 0;
                    for (auto& row : Mcore) for (int x : row) ones += x;
                    int area = max_rect_area(Mcore);
                    int alb = area > 0 ? (ones + area - 1) / area : 0;
                    auto sig = make_tuple(min(cn, cm), max(cn, cm), ones, area);
                    if (cmd > best_core_min_dim || alb > best_area_lb || (cmd >= 13 && seen_sig.insert(sig).second)) {
                        if (cmd > best_core_min_dim) best_core_min_dim = cmd;
                        if (alb > best_area_lb) best_area_lb = alb;
                        total_big++;
                        cout << "  CORE " << cn << "x" << cm << " (from " << nr << "x" << nc
                             << ", det=" << det << "): ones=" << ones
                             << ", max_rect=" << area << ", area_LB=" << alb << endl;
                        out << "MATRIX " << cn << " " << cm << " det=" << det << " ones=" << ones
                            << " max_rect=" << area << " area_LB=" << alb << "\n";
                        for (auto& row : Mcore) {
                            for (int x : row) out << x;
                            out << "\n";
                        }
                        out.flush();
                    }
                }
            }
            // Branch on remaining rows NOT already in closed_R
            int rem = 0;
            for (int k = idx; k < (int)extra_r.size(); k++) {
                int r = extra_r[k];
                if (!((closed_R >> r) & 1)) rem++;
            }
            if (nr + rem < 12) return;
            for (int k = idx; k < (int)extra_r.size(); k++) {
                int r = extra_r[k];
                if ((closed_R >> r) & 1) continue;
                uint64_t next_C = cur_C & row_adj[r];
                if (__builtin_popcountll(next_C) >= 12) {
                    self(self, k + 1, closed_R | (1ULL << r), next_C);
                }
            }
        };

        uint64_t init_C = ~0ULL >> 1; // all 63 cols (all compatible with basis_r)
        dfs(dfs, 0, basis_r_mask, init_C);
    }
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "Done! Checked " << nonsing << " nonsingular 6x6 bases in " << sec << "s. "
         << "best_min_dim=" << best_min_dim << ", best_core_min_dim=" << best_core_min_dim
         << ", best_area_lb=" << best_area_lb << ", saved=" << total_big << endl;
    return 0;
}
