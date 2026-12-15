#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

// Reuse clean self-contained primitives so this binary independently verifies
// left-vs-right CbO, Bareiss determinant agreement, canonicalizer invariance
// on all 213 maximal basic matrices, and extracts ALL k x k (k >= 8) and
// inclusion-maximal 2-sum-free basic real-rank-5 matrices via TWO independent paths.

static int64_t exact_det_small(int d, const int64_t M[5][5]) {
    if (d == 1) return M[0][0];
    if (d == 2) return M[0][0] * M[1][1] - M[0][1] * M[1][0];
    if (d == 3) {
        return M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
             - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
             + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
    }
    int64_t det = 0;
    int64_t sub[5][5];
    for (int col = 0; col < d; ++col) {
        if (M[0][col] == 0) continue;
        for (int i = 1; i < d; ++i) {
            int sc = 0;
            for (int j = 0; j < d; ++j) {
                if (j == col) continue;
                sub[i - 1][sc++] = M[i][j];
            }
        }
        int64_t cof = exact_det_small(d - 1, sub);
        if (col & 1) det -= M[0][col] * cof;
        else det += M[0][col] * cof;
    }
    return det;
}

static void exact_det_and_adj(int d, const uint32_t* rows, int64_t& det_out, int64_t adj_out[5][5]) {
    int64_t B[5][5] = {};
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            B[i][j] = (rows[i] >> j) & 1;

    det_out = exact_det_small(d, B);
    int64_t sub[5][5];
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) {
            int sr = 0;
            for (int r = 0; r < d; ++r) {
                if (r == i) continue;
                int sc = 0;
                for (int c = 0; c < d; ++c) {
                    if (c == j) continue;
                    sub[sr][sc++] = B[r][c];
                }
                ++sr;
            }
            int64_t minor_ij = exact_det_small(d - 1, sub);
            adj_out[j][i] = ((i + j) & 1) ? -minor_ij : minor_ij;
        }
    }
    if (det_out != 0) {
        for (int i = 0; i < d; ++i) {
            for (int j = 0; j < d; ++j) {
                int64_t p1 = 0, p2 = 0;
                for (int k = 0; k < d; ++k) {
                    p1 += B[i][k] * adj_out[k][j];
                    p2 += adj_out[i][k] * B[k][j];
                }
                int64_t target = (i == j) ? det_out : 0;
                assert(p1 == target && p2 == target);
            }
        }
    }
}

static int exact_rank_bareiss(int s, int t, const uint32_t* rows) {
    vector<vector<__int128>> A(s, vector<__int128>(t));
    for (int i = 0; i < s; ++i)
        for (int j = 0; j < t; ++j)
            A[i][j] = (rows[i] >> j) & 1;

    int rank = 0;
    __int128 prev_pivot = 1;
    for (int col = 0; col < t && rank < s; ++col) {
        int piv = -1;
        for (int i = rank; i < s; ++i) {
            if (A[i][col] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        if (piv != rank) swap(A[piv], A[rank]);
        __int128 cur_pivot = A[rank][col];
        for (int i = rank + 1; i < s; ++i) {
            for (int j = col + 1; j < t; ++j) {
                __int128 num = cur_pivot * A[i][j] - A[i][col] * A[rank][j];
                assert(num % prev_pivot == 0);
                A[i][j] = num / prev_pivot;
            }
            A[i][col] = 0;
        }
        prev_pivot = cur_pivot;
        ++rank;
    }
    return rank;
}

static bool is_basic_matrix(int s, int t, const uint32_t* rows) {
    for (int i = 0; i < s; ++i) {
        if (rows[i] == 0) return false;
        for (int j = i + 1; j < s; ++j)
            if (rows[i] == rows[j]) return false;
    }
    uint32_t cols[31] = {};
    for (int i = 0; i < s; ++i) {
        uint32_t m = rows[i];
        while (m) {
            int j = countr_zero(m);
            cols[j] |= (1u << i);
            m &= m - 1;
        }
    }
    for (int j = 0; j < t; ++j) {
        if (cols[j] == 0) return false;
        for (int k = j + 1; k < t; ++k)
            if (cols[j] == cols[k]) return false;
    }
    return true;
}

static bool has_2sum_vectors(int n, const uint32_t* vecs) {
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((vecs[i] & vecs[j]) != 0) continue;
            uint32_t sum = vecs[i] | vecs[j];
            for (int k = 0; k < n; ++k)
                if (vecs[k] == sum) return true;
        }
    }
    return false;
}

static bool has_2sum_property(int s, int t, const uint32_t* rows) {
    if (has_2sum_vectors(s, rows)) return true;
    uint32_t cols[31] = {};
    for (int i = 0; i < s; ++i) {
        uint32_t m = rows[i];
        while (m) {
            int j = countr_zero(m);
            cols[j] |= (1u << i);
            m &= m - 1;
        }
    }
    return has_2sum_vectors(t, cols);
}

// Check if matrix M (s x t, rank d) is genuinely inclusion-maximal among basic rank-d {0,1} matrices
static bool verify_genuinely_maximal(int d, int s, int t, const uint32_t* rows) {
    assert(is_basic_matrix(s, t, rows));
    assert(exact_rank_bareiss(s, t, rows) == d);

    // Find a d x d nonsingular submatrix B of M
    int r_idx[5], c_idx[5];
    bool found_basis = false;
    // Greedy pivot selection via Bareiss-like check on rows then cols
    vector<int> chosen_r;
    for (int i = 0; i < s && (int)chosen_r.size() < d; ++i) {
        vector<uint32_t> tmp;
        for (int r : chosen_r) tmp.push_back(rows[r]);
        tmp.push_back(rows[i]);
        if (exact_rank_bareiss((int)tmp.size(), t, tmp.data()) == (int)tmp.size()) {
            chosen_r.push_back(i);
        }
    }
    assert((int)chosen_r.size() == d);

    vector<int> chosen_c;
    for (int j = 0; j < t && (int)chosen_c.size() < d; ++j) {
        uint32_t sub[5] = {};
        for (int a = 0; a < d; ++a) {
            uint32_t v = 0;
            for (size_t b = 0; b < chosen_c.size(); ++b)
                if ((rows[chosen_r[a]] >> chosen_c[b]) & 1u) v |= (1u << b);
            if ((rows[chosen_r[a]] >> j) & 1u) v |= (1u << chosen_c.size());
            sub[a] = v;
        }
        if (exact_rank_bareiss(d, (int)chosen_c.size() + 1, sub) == (int)chosen_c.size() + 1) {
            chosen_c.push_back(j);
        }
    }
    assert((int)chosen_c.size() == d);
    for (int a = 0; a < d; ++a) { r_idx[a] = chosen_r[a]; c_idx[a] = chosen_c[a]; }

    uint32_t B_rows[5] = {};
    for (int a = 0; a < d; ++a)
        for (int b = 0; b < d; ++b)
            if ((rows[r_idx[a]] >> c_idx[b]) & 1u) B_rows[a] |= (1u << b);

    int64_t detB = 0, adjB[5][5] = {};
    exact_det_and_adj(d, B_rows, detB, adjB);
    assert(detB != 0);
    found_basis = true;
    assert(found_basis);

    // Project all existing rows onto chosen_c, and all existing cols onto chosen_r
    uint32_t exist_R = 0, exist_C = 0;
    for (int i = 0; i < s; ++i) {
        uint32_t p = 0;
        for (int b = 0; b < d; ++b)
            if ((rows[i] >> c_idx[b]) & 1u) p |= (1u << b);
        assert(p != 0);
        exist_R |= (1u << (p - 1));
    }
    for (int j = 0; j < t; ++j) {
        uint32_t p = 0;
        for (int a = 0; a < d; ++a)
            if ((rows[r_idx[a]] >> j) & 1u) p |= (1u << a);
        assert(p != 0);
        exist_C |= (1u << (p - 1));
    }
    assert(popcount(exist_R) == s);
    assert(popcount(exist_C) == t);

    int n = (1 << d) - 1;
    // Check no new row r in {1..n} \ exist_R is compatible with all c in exist_C
    for (int r = 1; r <= n; ++r) {
        if (exist_R & (1u << (r - 1))) continue;
        bool ok = true;
        for (int c = 1; c <= n; ++c) {
            if (!(exist_C & (1u << (c - 1)))) continue;
            int64_t v = 0;
            for (int a = 0; a < d; ++a) if ((r >> a) & 1)
                for (int b = 0; b < d; ++b) if ((c >> b) & 1)
                    v += adjB[a][b];
            if (v != 0 && v != detB) { ok = false; break; }
        }
        if (ok) return false; // could add row r!
    }
    // Check no new col c in {1..n} \ exist_C is compatible with all r in exist_R
    for (int c = 1; c <= n; ++c) {
        if (exist_C & (1u << (c - 1))) continue;
        bool ok = true;
        for (int r = 1; r <= n; ++r) {
            if (!(exist_R & (1u << (r - 1)))) continue;
            int64_t v = 0;
            for (int a = 0; a < d; ++a) if ((r >> a) & 1)
                for (int b = 0; b < d; ++b) if ((c >> b) & 1)
                    v += adjB[a][b];
            if (v != 0 && v != detB) { ok = false; break; }
        }
        if (ok) return false; // could add col c!
    }
    return true;
}

// ============================================================================
// Canonicalizer (exact copy from classify.cpp)
// ============================================================================

struct CanonMat {
    uint8_t s = 0;
    uint8_t t = 0;
    array<uint32_t, 31> rows{};

    bool operator==(const CanonMat& o) const {
        if (s != o.s || t != o.t) return false;
        for (int i = 0; i < s; ++i) if (rows[i] != o.rows[i]) return false;
        return true;
    }
    bool operator<(const CanonMat& o) const {
        if (s != o.s) return s < o.s;
        if (t != o.t) return t < o.t;
        for (int i = 0; i < s; ++i) if (rows[i] != o.rows[i]) return rows[i] < o.rows[i];
        return false;
    }
};

struct CanonMatHash {
    size_t operator()(const CanonMat& m) const noexcept {
        uint64_t h = (uint64_t(m.s) << 8) | m.t;
        h = (h ^ 0x9e3779b97f4a7c15ULL) * 0xbf58476d1ce4e5b9ULL;
        for (int i = 0; i < m.s; ++i)
            h ^= uint64_t(m.rows[i]) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        h ^= h >> 30;
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27;
        h *= 0x94d049bb133111ebULL;
        h ^= h >> 31;
        return static_cast<size_t>(h);
    }
};

struct RectCanonicalizer {
    int s, t;
    array<uint32_t, 31> row_adj{};
    array<uint32_t, 31> col_adj{};

    struct Part {
        uint8_t nr = 0, nc = 0;
        array<uint32_t, 31> R{}, C{};
    };
    struct Aut {
        array<uint8_t, 31> pR{}, pC{};
    };

    bool has_best = false, has_first = false;
    array<uint32_t, 31> best_mat{}, first_mat{};
    array<uint8_t, 31> best_permR{}, best_permC{}, first_permR{}, first_permC{};
    vector<Aut> auts;

    static int cmp_mat(int s, const array<uint32_t, 31>& a, const array<uint32_t, 31>& b) {
        for (int i = 0; i < s; ++i)
            if (a[i] != b[i]) return (a[i] < b[i]) ? -1 : 1;
        return 0;
    }

    void refine(Part& P) const {
        bool changed = true;
        uint8_t sigs[31][31], elems[31];
        while (changed) {
            changed = false;
            for (int a = 0; a < P.nr; ++a) {
                uint32_t cell = P.R[a];
                if ((cell & (cell - 1)) == 0) continue;
                int cnt = 0;
                uint32_t m = cell;
                while (m) {
                    int r = countr_zero(m);
                    elems[cnt] = static_cast<uint8_t>(r);
                    for (int b = 0; b < P.nc; ++b)
                        sigs[cnt][b] = static_cast<uint8_t>(popcount(row_adj[r] & P.C[b]));
                    ++cnt;
                    m &= m - 1;
                }
                uint8_t order[31];
                for (int k = 0; k < cnt; ++k) order[k] = static_cast<uint8_t>(k);
                int nc = P.nc;
                sort(order, order + cnt, [&](uint8_t x, uint8_t y) {
                    for (int b = 0; b < nc; ++b)
                        if (sigs[x][b] != sigs[y][b]) return sigs[x][b] < sigs[y][b];
                    return false;
                });
                bool split = false;
                for (int k = 1; k < cnt && !split; ++k)
                    for (int b = 0; b < nc; ++b)
                        if (sigs[order[k]][b] != sigs[order[k - 1]][b]) { split = true; break; }
                if (split) {
                    uint32_t new_cells[31];
                    int nnew = 0;
                    new_cells[0] = (1u << elems[order[0]]);
                    for (int k = 1; k < cnt; ++k) {
                        bool same = true;
                        for (int b = 0; b < nc; ++b)
                            if (sigs[order[k]][b] != sigs[order[k - 1]][b]) { same = false; break; }
                        if (same) new_cells[nnew] |= (1u << elems[order[k]]);
                        else new_cells[++nnew] = (1u << elems[order[k]]);
                    }
                    ++nnew;
                    int extra = nnew - 1;
                    for (int k = P.nr - 1; k > a; --k) P.R[k + extra] = P.R[k];
                    for (int k = 0; k < nnew; ++k) P.R[a + k] = new_cells[k];
                    P.nr += extra;
                    a += extra;
                    changed = true;
                }
            }
            for (int b = 0; b < P.nc; ++b) {
                uint32_t cell = P.C[b];
                if ((cell & (cell - 1)) == 0) continue;
                int cnt = 0;
                uint32_t m = cell;
                while (m) {
                    int c = countr_zero(m);
                    elems[cnt] = static_cast<uint8_t>(c);
                    for (int a = 0; a < P.nr; ++a)
                        sigs[cnt][a] = static_cast<uint8_t>(popcount(col_adj[c] & P.R[a]));
                    ++cnt;
                    m &= m - 1;
                }
                uint8_t order[31];
                for (int k = 0; k < cnt; ++k) order[k] = static_cast<uint8_t>(k);
                int nr = P.nr;
                sort(order, order + cnt, [&](uint8_t x, uint8_t y) {
                    for (int a = 0; a < nr; ++a)
                        if (sigs[x][a] != sigs[y][a]) return sigs[x][a] < sigs[y][a];
                    return false;
                });
                bool split = false;
                for (int k = 1; k < cnt && !split; ++k)
                    for (int a = 0; a < nr; ++a)
                        if (sigs[order[k]][a] != sigs[order[k - 1]][a]) { split = true; break; }
                if (split) {
                    uint32_t new_cells[31];
                    int nnew = 0;
                    new_cells[0] = (1u << elems[order[0]]);
                    for (int k = 1; k < cnt; ++k) {
                        bool same = true;
                        for (int a = 0; a < nr; ++a)
                            if (sigs[order[k]][a] != sigs[order[k - 1]][a]) { same = false; break; }
                        if (same) new_cells[nnew] |= (1u << elems[order[k]]);
                        else new_cells[++nnew] = (1u << elems[order[k]]);
                    }
                    ++nnew;
                    int extra = nnew - 1;
                    for (int k = P.nc - 1; k > b; --k) P.C[k + extra] = P.C[k];
                    for (int k = 0; k < nnew; ++k) P.C[b + k] = new_cells[k];
                    P.nc += extra;
                    b += extra;
                    changed = true;
                }
            }
        }
    }

    bool can_prune_by_best(const Part& P) const {
        if (!has_best) return false;
        int row_pos = 0;
        for (int a = 0; a < P.nr; ++a) {
            uint32_t rcell = P.R[a];
            if ((rcell & (rcell - 1)) != 0) return false;
            int r = countr_zero(rcell);
            uint32_t radj = row_adj[r];
            uint32_t best_r = best_mat[row_pos];
            int col_pos = 0;
            for (int b = 0; b < P.nc; ++b) {
                uint32_t ccell = P.C[b];
                int csz = popcount(ccell);
                int ones = popcount(radj & ccell);
                if (ones == 0) {
                    for (int k = 0; k < csz; ++k) {
                        uint32_t bbit = (best_r >> (t - 1 - (col_pos + k))) & 1u;
                        if (0u < bbit) return false;
                    }
                } else if (ones == csz) {
                    for (int k = 0; k < csz; ++k) {
                        uint32_t bbit = (best_r >> (t - 1 - (col_pos + k))) & 1u;
                        if (1u > bbit) return true;
                    }
                } else {
                    int zeros = csz - ones;
                    for (int k = 0; k < csz; ++k) {
                        uint32_t min_bit = (k < zeros) ? 0u : 1u;
                        uint32_t bbit = (best_r >> (t - 1 - (col_pos + k))) & 1u;
                        if (min_bit < bbit) return false;
                        if (min_bit > bbit) return true;
                    }
                    return false;
                }
                col_pos += csz;
            }
            ++row_pos;
        }
        return false;
    }

    void record_aut(const array<uint8_t, 31>& refR, const array<uint8_t, 31>& refC,
                    const array<uint8_t, 31>& curR, const array<uint8_t, 31>& curC) {
        Aut g;
        bool is_id = true;
        for (int a = 0; a < s; ++a) { g.pR[refR[a]] = curR[a]; if (refR[a] != curR[a]) is_id = false; }
        for (int b = 0; b < t; ++b) { g.pC[refC[b]] = curC[b]; if (refC[b] != curC[b]) is_id = false; }
        if (is_id) return;
        for (int i = 0; i < s; ++i)
            for (int j = 0; j < t; ++j)
                assert(((row_adj[i] >> j) & 1u) == ((row_adj[g.pR[i]] >> g.pC[j]) & 1u));
        if (auts.size() < 256) auts.push_back(g);
    }

    void dfs(Part P) {
        refine(P);
        if (can_prune_by_best(P)) return;
        if (P.nr == s && P.nc == t) {
            array<uint8_t, 31> permR{}, permC{};
            for (int a = 0; a < s; ++a) permR[a] = static_cast<uint8_t>(countr_zero(P.R[a]));
            for (int b = 0; b < t; ++b) permC[b] = static_cast<uint8_t>(countr_zero(P.C[b]));
            array<uint32_t, 31> mat{};
            for (int a = 0; a < s; ++a) {
                uint32_t r = row_adj[permR[a]], val = 0;
                for (int b = 0; b < t; ++b)
                    if ((r >> permC[b]) & 1u) val |= (1u << (t - 1 - b));
                mat[a] = val;
            }
            if (!has_first) { has_first = true; first_mat = mat; first_permR = permR; first_permC = permC; }
            else if (cmp_mat(s, mat, first_mat) == 0) record_aut(first_permR, first_permC, permR, permC);
            if (!has_best) { has_best = true; best_mat = mat; best_permR = permR; best_permC = permC; }
            else {
                int c = cmp_mat(s, mat, best_mat);
                if (c < 0) { best_mat = mat; best_permR = permR; best_permC = permC; }
                else if (c == 0) record_aut(best_permR, best_permC, permR, permC);
            }
            return;
        }

        bool target_is_row = true;
        int target_idx = -1, best_sz = 100;
        for (int a = 0; a < P.nr; ++a) {
            int sz = popcount(P.R[a]);
            if (sz > 1 && sz < best_sz) { best_sz = sz; target_is_row = true; target_idx = a; }
        }
        for (int b = 0; b < P.nc; ++b) {
            int sz = popcount(P.C[b]);
            if (sz > 1 && sz < best_sz) { best_sz = sz; target_is_row = false; target_idx = b; }
        }
        uint8_t cellR[31], cellC[31];
        for (int a = 0; a < P.nr; ++a) { uint32_t m = P.R[a]; while (m) { cellR[countr_zero(m)] = static_cast<uint8_t>(a); m &= m - 1; } }
        for (int b = 0; b < P.nc; ++b) { uint32_t m = P.C[b]; while (m) { cellC[countr_zero(m)] = static_cast<uint8_t>(b); m &= m - 1; } }

        uint32_t target_mask = target_is_row ? P.R[target_idx] : P.C[target_idx];
        uint32_t skipped = 0, iter = target_mask;
        while (iter) {
            int x = countr_zero(iter);
            iter &= iter - 1;
            if (skipped & (1u << x)) continue;
            Part child = P;
            if (target_is_row) {
                for (int k = child.nr; k > target_idx + 1; --k) child.R[k] = child.R[k - 1];
                child.R[target_idx] = (1u << x);
                child.R[target_idx + 1] = target_mask ^ (1u << x);
                ++child.nr;
            } else {
                for (int k = child.nc; k > target_idx + 1; --k) child.C[k] = child.C[k - 1];
                child.C[target_idx] = (1u << x);
                child.C[target_idx + 1] = target_mask ^ (1u << x);
                ++child.nc;
            }
            dfs(child);
            skipped |= (1u << x);
            if (!auts.empty()) {
                bool expanded = true;
                while (expanded) {
                    expanded = false;
                    for (const auto& g : auts) {
                        bool ok = true;
                        for (int i = 0; i < s; ++i) if (cellR[g.pR[i]] != cellR[i]) { ok = false; break; }
                        if (!ok) continue;
                        for (int j = 0; j < t; ++j) if (cellC[g.pC[j]] != cellC[j]) { ok = false; break; }
                        if (!ok) continue;
                        uint32_t cur = skipped;
                        while (cur) {
                            int v = countr_zero(cur); cur &= cur - 1;
                            int img = target_is_row ? g.pR[v] : g.pC[v];
                            if (!(skipped & (1u << img))) { skipped |= (1u << img); expanded = true; }
                        }
                    }
                }
            }
        }
    }

    array<uint32_t, 31> run(int s_in, int t_in, const uint32_t* rows) {
        s = s_in; t = t_in;
        row_adj.fill(0); col_adj.fill(0);
        for (int i = 0; i < s; ++i) {
            row_adj[i] = rows[i];
            uint32_t m = rows[i];
            while (m) { col_adj[countr_zero(m)] |= (1u << i); m &= m - 1; }
        }
        has_best = has_first = false;
        auts.clear();
        Part root;
        root.nr = root.nc = 1;
        root.R[0] = (1u << s) - 1u;
        root.C[0] = (1u << t) - 1u;
        dfs(root);
        assert(has_best);
        return best_mat;
    }
};

static CanonMat canonicalize_matrix(int s, int t, const uint32_t* rows) {
    RectCanonicalizer rc;
    auto build_tr = [&](int sr, const uint32_t* r, array<uint32_t, 31>& out) {
        out.fill(0);
        for (int i = 0; i < sr; ++i) {
            uint32_t m = r[i];
            while (m) { out[countr_zero(m)] |= (1u << i); m &= m - 1; }
        }
    };
    CanonMat res;
    if (s < t) {
        res.s = static_cast<uint8_t>(s); res.t = static_cast<uint8_t>(t);
        res.rows = rc.run(s, t, rows);
    } else if (s > t) {
        array<uint32_t, 31> tr{}; build_tr(s, rows, tr);
        res.s = static_cast<uint8_t>(t); res.t = static_cast<uint8_t>(s);
        res.rows = rc.run(t, s, tr.data());
    } else {
        auto m1 = rc.run(s, t, rows);
        array<uint32_t, 31> tr{}; build_tr(s, rows, tr);
        auto m2 = rc.run(s, t, tr.data());
        res.s = static_cast<uint8_t>(s); res.t = static_cast<uint8_t>(t);
        res.rows = (RectCanonicalizer::cmp_mat(s, m1, m2) <= 0) ? m1 : m2;
    }
    return res;
}

struct CompatGraph {
    int d = 5, n = 31;
    uint32_t basis_rows_mask = 0, basis_cols_mask = 0;
    array<uint32_t, 31> adjL{}, adjR{}, val_mat{};
};

static CompatGraph build_compat_graph(const array<uint32_t, 5>& B_rows) {
    CompatGraph G;
    int64_t detB = 0, adjB[5][5] = {};
    exact_det_and_adj(5, B_rows.data(), detB, adjB);
    assert(detB != 0);

    array<uint32_t, 5> B_cols{};
    for (int i = 0; i < 5; ++i) {
        G.basis_rows_mask |= (1u << (B_rows[i] - 1));
        for (int j = 0; j < 5; ++j)
            if ((B_rows[i] >> j) & 1u) B_cols[j] |= (1u << i);
    }
    for (int j = 0; j < 5; ++j) G.basis_cols_mask |= (1u << (B_cols[j] - 1));

    int64_t rAdj[31][5] = {};
    for (int r = 1; r <= 31; ++r)
        for (int j = 0; j < 5; ++j) {
            int64_t s = 0;
            for (int i = 0; i < 5; ++i) if ((r >> i) & 1) s += adjB[i][j];
            rAdj[r - 1][j] = s;
        }
    for (int r = 1; r <= 31; ++r) {
        uint32_t mc = 0, m1 = 0;
        for (int c = 1; c <= 31; ++c) {
            int64_t v = 0;
            for (int j = 0; j < 5; ++j) if ((c >> j) & 1) v += rAdj[r - 1][j];
            if (v == 0) mc |= (1u << (c - 1));
            else if (v == detB) { mc |= (1u << (c - 1)); m1 |= (1u << (c - 1)); }
        }
        G.adjL[r - 1] = mc;
        G.val_mat[r - 1] = m1;
    }
    for (int c = 0; c < 31; ++c) {
        uint32_t m = 0;
        for (int r = 0; r < 31; ++r) if ((G.adjL[r] >> c) & 1u) m |= (1u << r);
        G.adjR[c] = m;
    }
    return G;
}

static void extract_submatrix(const CompatGraph& G, uint32_t R_mask, uint32_t C_mask,
                              int& s_out, int& t_out, array<uint32_t, 31>& rows_out) {
    int col_ids[31];
    t_out = 0;
    for (uint32_t cm = C_mask; cm; cm &= cm - 1) col_ids[t_out++] = countr_zero(cm);
    s_out = 0;
    rows_out.fill(0);
    for (uint32_t rm = R_mask; rm; rm &= rm - 1) {
        int r = countr_zero(rm);
        assert((G.adjL[r] & C_mask) == C_mask);
        uint32_t vrow = G.val_mat[r], packed = 0;
        for (int j = 0; j < t_out; ++j)
            if ((vrow >> col_ids[j]) & 1u) packed |= (1u << j);
        rows_out[s_out++] = packed;
    }
}

static string format_matrix_rows_json(const CanonMat& M) {
    ostringstream oss;
    oss << "[";
    for (int i = 0; i < M.s; ++i) {
        if (i) oss << ",";
        oss << "\"";
        for (int j = 0; j < M.t; ++j)
            oss << (((M.rows[i] >> (M.t - 1 - j)) & 1u) ? '1' : '0');
        oss << "\"";
    }
    oss << "]";
    return oss.str();
}

static uint64_t pack5(const array<uint32_t, 5>& r) {
    uint64_t c = 0;
    for (int i = 0; i < 5; ++i) c = (c << 5) | r[i];
    return c;
}

static uint64_t canon5_basis(const array<uint32_t, 5>& rows, array<uint32_t, 5>& min_rows) {
    array<uint32_t, 5> tr{};
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            if ((rows[i] >> j) & 1u) tr[j] |= (1u << i);
    uint64_t min_c = UINT64_MAX;
    auto eval = [&](const array<uint32_t, 5>& src) {
        array<int, 5> p = {0, 1, 2, 3, 4};
        do {
            array<uint32_t, 5> cur{};
            for (int i = 0; i < 5; ++i) {
                uint32_t v = 0, r = src[i];
                for (int j = 0; j < 5; ++j) if ((r >> p[j]) & 1u) v |= (1u << j);
                cur[i] = v;
            }
            sort(cur.begin(), cur.end());
            uint64_t c = pack5(cur);
            if (c < min_c) { min_c = c; min_rows = cur; }
        } while (next_permutation(p.begin(), p.end()));
    };
    eval(rows);
    eval(tr);
    return min_c;
}

int main() {
    const string out_dir = "./rank5/results";
    auto t0 = chrono::steady_clock::now();

    // ------------------------------------------------------------------------
    // CHECK 1: Verify exact_det_small vs Bareiss rank == 5 on ALL 169,911 5-subsets!
    // ------------------------------------------------------------------------
    cout << "[Check 1] Checking exact_det_small vs Bareiss rank==5 on ALL 169,911 5-subsets of {1..31}...\n";
    vector<array<uint32_t, 5>> basis_reps;
    unordered_map<uint64_t, array<uint32_t, 5>> bmap;
    uint64_t nonsing_subsets = 0;
    {
        array<uint32_t, 5> cur{};
        function<void(int, int)> gen = [&](int idx, int sv) {
            if (idx == 5) {
                int64_t B[5][5] = {};
                for (int i = 0; i < 5; ++i)
                    for (int j = 0; j < 5; ++j)
                        B[i][j] = (cur[i] >> j) & 1;
                int64_t det = exact_det_small(5, B);
                int rk = exact_rank_bareiss(5, 5, cur.data());
                assert((det != 0) == (rk == 5));
                if (det != 0) {
                    ++nonsing_subsets;
                    array<uint32_t, 5> mr{};
                    uint64_t c = canon5_basis(cur, mr);
                    bmap.emplace(c, mr);
                }
                return;
            }
            for (int v = sv; v <= 31 - (4 - idx); ++v) {
                cur[idx] = static_cast<uint32_t>(v);
                gen(idx + 1, v + 1);
            }
        };
        gen(0, 1);
    }
    assert(nonsing_subsets * 120ULL == 12514320ULL);
    assert(bmap.size() == 661);
    for (const auto& kv : bmap) basis_reps.push_back(kv.second);
    cout << "  PASSED! All 169,911 5-subsets checked: exact det != 0 iff Bareiss rank == 5; "
         << "12,514,320 ordered nonsingular matrices, 661 classes.\n";

    // ------------------------------------------------------------------------
    // CHECK 2: Left-vs-Right CbO agreement on ALL 661 classes + collect 213 maximals
    // ------------------------------------------------------------------------
    cout << "[Check 2] Running Left-CbO vs Right-CbO exact equality check on ALL 661 classes...\n";
    unordered_set<CanonMat, CanonMatHash> global_maximals;
    mutex mtx;
    atomic<size_t> next_b{0};
    atomic<uint64_t> total_bicliques_L{0}, total_bicliques_R{0};
    int nthreads = max(1u, thread::hardware_concurrency());

    {
        auto worker = [&]() {
            unordered_set<CanonMat, CanonMatHash> local_max;
            uint64_t cntL = 0, cntR = 0;
            const uint32_t ALL = (1u << 31) - 1u;
            while (true) {
                size_t idx = next_b.fetch_add(1);
                if (idx >= basis_reps.size()) break;
                CompatGraph G = build_compat_graph(basis_reps[idx]);

                auto commonL = [&](uint32_t B_mask) {
                    uint32_t res = ALL;
                    for (uint32_t m = B_mask; m; m &= m - 1) res &= G.adjR[countr_zero(m)];
                    return res;
                };
                auto commonR = [&](uint32_t A_mask) {
                    uint32_t res = ALL;
                    for (uint32_t m = A_mask; m; m &= m - 1) res &= G.adjL[countr_zero(m)];
                    return res;
                };

                vector<uint64_t> setL, setR;
                function<void(uint32_t, uint32_t, int)> cboL = [&](uint32_t A, uint32_t B, int su) {
                    assert(commonR(A) == B && commonL(B) == A);
                    setL.push_back((uint64_t(A) << 32) | B);
                    int s = 0, t = 0;
                    array<uint32_t, 31> mat{};
                    extract_submatrix(G, A, B, s, t, mat);
                    local_max.insert(canonicalize_matrix(s, t, mat.data()));
                    for (int u = su; u < 31; ++u) {
                        if (A & (1u << u)) continue;
                        uint32_t Bn = B & G.adjL[u];
                        uint32_t An = commonL(Bn);
                        uint32_t bef = (u == 0) ? 0u : ((1u << u) - 1u);
                        if (((An ^ A) & bef) != 0) continue;
                        cboL(An, Bn, u + 1);
                    }
                };
                function<void(uint32_t, uint32_t, int)> cboR = [&](uint32_t B, uint32_t A, int sv) {
                    assert(commonL(B) == A && commonR(A) == B);
                    setR.push_back((uint64_t(A) << 32) | B);
                    for (int v = sv; v < 31; ++v) {
                        if (B & (1u << v)) continue;
                        uint32_t An = A & G.adjR[v];
                        uint32_t Bn = commonR(An);
                        uint32_t bef = (v == 0) ? 0u : ((1u << v) - 1u);
                        if (((Bn ^ B) & bef) != 0) continue;
                        cboR(Bn, An, v + 1);
                    }
                };

                cboL(G.basis_rows_mask, ALL, 0);
                cboR(G.basis_cols_mask, ALL, 0);
                sort(setL.begin(), setL.end());
                sort(setR.begin(), setR.end());
                assert(setL.size() == setR.size());
                assert(setL == setR);
                // Ensure no duplicates within either set
                assert(unique(setL.begin(), setL.end()) == setL.end());
                cntL += setL.size();
                cntR += setR.size();
            }
            total_bicliques_L.fetch_add(cntL);
            total_bicliques_R.fetch_add(cntR);
            lock_guard<mutex> lk(mtx);
            for (const auto& m : local_max) global_maximals.insert(m);
        };
        vector<thread> ths;
        for (int i = 0; i < nthreads; ++i) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
    }
    assert(total_bicliques_L.load() == total_bicliques_R.load());
    assert(total_bicliques_L.load() == 2035087ULL);
    vector<CanonMat> maximals(global_maximals.begin(), global_maximals.end());
    sort(maximals.begin(), maximals.end());
    assert(maximals.size() == 213);
    cout << "  PASSED! Left-CbO == Right-CbO on ALL 661 classes (" << total_bicliques_L.load()
         << " bicliques), 213 unique maximal classes!\n";

    // ------------------------------------------------------------------------
    // CHECK 3: Verify genuine inclusion-maximality + canonicalizer invariance on ALL 213 maximals
    // ------------------------------------------------------------------------
    cout << "[Check 3] Verifying genuine inclusion-maximality & canonicalizer invariance on ALL 213 maximals...\n";
    {
        mt19937_64 rng(1234567);
        for (const auto& M : maximals) {
            assert(verify_genuinely_maximal(5, M.s, M.t, M.rows.data()));
            for (int trial = 0; trial < 20; ++trial) {
                vector<int> rp(M.s), cp(M.t);
                iota(rp.begin(), rp.end(), 0);
                iota(cp.begin(), cp.end(), 0);
                shuffle(rp.begin(), rp.end(), rng);
                shuffle(cp.begin(), cp.end(), rng);
                bool do_tr = (rng() & 1);
                int ns = do_tr ? M.t : M.s;
                int nt = do_tr ? M.s : M.t;
                vector<uint32_t> pm(ns, 0);
                for (int i = 0; i < M.s; ++i)
                    for (int j = 0; j < M.t; ++j)
                        if ((M.rows[i] >> j) & 1u) {
                            int ni = rp[i], nj = cp[j];
                            if (do_tr) swap(ni, nj);
                            pm[ni] |= (1u << nj);
                        }
                CanonMat c = canonicalize_matrix(ns, nt, pm.data());
                assert(c == M);
            }
        }
    }
    cout << "  PASSED! All 213 maximal basic matrices are genuinely inclusion-maximal and 100% canonical-invariant (4260/4260 perm/transpose checks)!\n";

    // ------------------------------------------------------------------------
    // STEP 4A: Extract ALL k x k (k = 8, 9, 10, 11) 2-sum-free basic real-rank-5 matrices
    // via BOTH Method 1 (from the 213 maximals) AND Method 2 (directly from 661 G(B) graphs)!
    // ------------------------------------------------------------------------
    cout << "[Step 4A] Enumerating ALL k x k 2-sum-free basic real-rank-5 matrices (k = 8, 9, 10, 11)...\n";

    // Precompute sum triples in 1..31 for Method 2
    vector<vector<uint32_t>> triples_with(31);
    for (int a = 1; a <= 31; ++a)
        for (int b = a + 1; b <= 31; ++b) {
            if ((a & b) != 0) continue;
            int c = a | b;
            uint32_t tri = (1u << (a - 1)) | (1u << (b - 1)) | (1u << (c - 1));
            triples_with[a - 1].push_back(tri ^ (1u << (a - 1)));
            triples_with[b - 1].push_back(tri ^ (1u << (b - 1)));
            triples_with[c - 1].push_back(tri ^ (1u << (c - 1)));
        }
    auto adds_2sum_31 = [&](uint32_t mask, int v) -> bool {
        for (uint32_t pm : triples_with[v])
            if ((mask & pm) == pm) return true;
        return false;
    };

    auto method1_square_no2sum = [&](int k) -> vector<CanonMat> {
        unordered_set<CanonMat, CanonMatHash> found;
        for (const auto& M : maximals) {
            if (M.s < k || M.t < k) continue;
            int s = M.s, t = M.t;
            // Build row/col bad triples
            vector<uint32_t> badR, badC;
            for (int i = 0; i < s; ++i)
                for (int j = i + 1; j < s; ++j) {
                    if ((M.rows[i] & M.rows[j]) != 0) continue;
                    uint32_t sum = M.rows[i] | M.rows[j];
                    for (int l = 0; l < s; ++l)
                        if (M.rows[l] == sum) badR.push_back((1u << i) | (1u << j) | (1u << l));
                }
            uint32_t cols[31] = {};
            for (int i = 0; i < s; ++i)
                for (uint32_t m = M.rows[i]; m; m &= m - 1)
                    cols[countr_zero(m)] |= (1u << i);
            for (int i = 0; i < t; ++i)
                for (int j = i + 1; j < t; ++j) {
                    if ((cols[i] & cols[j]) != 0) continue;
                    uint32_t sum = cols[i] | cols[j];
                    for (int l = 0; l < t; ++l)
                        if (cols[l] == sum) badC.push_back((1u << i) | (1u << j) | (1u << l));
                }

            vector<uint32_t> goodR, goodC;
            function<void(int, int, uint32_t)> genR = [&](int idx, int ch, uint32_t mask) {
                if (ch == k) { goodR.push_back(mask); return; }
                if (s - idx < k - ch) return;
                uint32_t nm = mask | (1u << idx);
                bool ok = true;
                for (uint32_t tri : badR) if ((nm & tri) == tri) { ok = false; break; }
                if (ok) genR(idx + 1, ch + 1, nm);
                genR(idx + 1, ch, mask);
            };
            function<void(int, int, uint32_t)> genC = [&](int idx, int ch, uint32_t mask) {
                if (ch == k) { goodC.push_back(mask); return; }
                if (t - idx < k - ch) return;
                uint32_t nm = mask | (1u << idx);
                bool ok = true;
                for (uint32_t tri : badC) if ((nm & tri) == tri) { ok = false; break; }
                if (ok) genC(idx + 1, ch + 1, nm);
                genC(idx + 1, ch, mask);
            };
            genR(0, 0, 0);
            if (goodR.empty()) continue;
            genC(0, 0, 0);
            if (goodC.empty()) continue;

            for (uint32_t rm : goodR) {
                int r_ids[31], nr = 0;
                for (uint32_t m = rm; m; m &= m - 1) r_ids[nr++] = countr_zero(m);
                for (uint32_t cm : goodC) {
                    int c_ids[31], nc = 0;
                    for (uint32_t m = cm; m; m &= m - 1) c_ids[nc++] = countr_zero(m);
                    uint32_t sub[31] = {};
                    for (int i = 0; i < k; ++i) {
                        uint32_t orig_r = M.rows[r_ids[i]], packed = 0;
                        for (int j = 0; j < k; ++j)
                            if ((orig_r >> c_ids[j]) & 1u) packed |= (1u << j);
                        sub[i] = packed;
                    }
                    if (!is_basic_matrix(k, k, sub)) continue;
                    if (has_2sum_property(k, k, sub)) continue;
                    if (exact_rank_bareiss(k, k, sub) != 5) continue;
                    found.insert(canonicalize_matrix(k, k, sub));
                }
            }
        }
        vector<CanonMat> out(found.begin(), found.end());
        sort(out.begin(), out.end());
        return out;
    };

    auto method2_square_no2sum = [&](int k) -> vector<CanonMat> {
        unordered_set<CanonMat, CanonMatHash> global_found;
        mutex m2;
        atomic<size_t> idx_atom{0};
        auto worker = [&]() {
            unordered_set<CanonMat, CanonMatHash> local_found;
            const uint32_t ALL = (1u << 31) - 1u;
            while (true) {
                size_t bi = idx_atom.fetch_add(1);
                if (bi >= basis_reps.size()) break;
                CompatGraph G = build_compat_graph(basis_reps[bi]);

                function<void(uint32_t, uint32_t, int, int)> genR =
                    [&](uint32_t R_mask, uint32_t C_avail, int r_cnt, int su) {
                    if (popcount(C_avail) < k) return;
                    if (r_cnt == k) {
                        uint32_t extra_c = C_avail ^ G.basis_cols_mask;
                        int avail[31], na = 0;
                        for (uint32_t m = extra_c; m; m &= m - 1) avail[na++] = countr_zero(m);
                        int need = k - 5;
                        function<void(int, int, uint32_t)> genC = [&](int ci, int ch, uint32_t C_mask) {
                            if (ch == need) {
                                int sr = 0, tc = 0;
                                array<uint32_t, 31> mat{};
                                extract_submatrix(G, R_mask, C_mask, sr, tc, mat);
                                local_found.insert(canonicalize_matrix(sr, tc, mat.data()));
                                return;
                            }
                            if (na - ci < need - ch) return;
                            int v = avail[ci];
                            if (!adds_2sum_31(C_mask, v)) genC(ci + 1, ch + 1, C_mask | (1u << v));
                            genC(ci + 1, ch, C_mask);
                        };
                        genC(0, 0, G.basis_cols_mask);
                        return;
                    }
                    int need_r = k - r_cnt;
                    for (int u = su; u <= 31 - need_r; ++u) {
                        if (R_mask & (1u << u)) continue;
                        if (adds_2sum_31(R_mask, u)) continue;
                        uint32_t nC = C_avail & G.adjL[u];
                        if (popcount(nC) < k) continue;
                        genR(R_mask | (1u << u), nC, r_cnt + 1, u + 1);
                    }
                };
                genR(G.basis_rows_mask, ALL, 5, 0);
            }
            lock_guard<mutex> lk(m2);
            for (const auto& m : local_found) global_found.insert(m);
        };
        vector<thread> ths;
        for (int i = 0; i < nthreads; ++i) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
        vector<CanonMat> out(global_found.begin(), global_found.end());
        sort(out.begin(), out.end());
        return out;
    };

    map<int, vector<CanonMat>> sq_no2sum;
    for (int k : {8, 9, 10, 11}) {
        auto m1 = method1_square_no2sum(k);
        auto m2 = method2_square_no2sum(k);
        assert(m1 == m2);
        sq_no2sum[k] = m1;
        cout << "  " << k << "x" << k << " 2-sum-free basic real-rank-5 classes: " << m1.size()
             << " (Method 1 from maximals == Method 2 direct G(B): EXACT MATCH!)\n";
    }

    // ------------------------------------------------------------------------
    // STEP 4B: Enumerate ALL inclusion-maximal 2-sum-free basic real-rank-5 matrices
    // with min(s, t) >= 8 (and also check if any exist with min(s, t) >= 9, 10, 11)
    // directly from ALL 213 maximal basic matrices (or G(B))!
    // Wait: let's enumerate ALL inclusion-maximal 2-sum-free basic real-rank-5 matrices
    // with min(s, t) >= 8 directly via G(B) to guarantee 100% completeness!
    // ------------------------------------------------------------------------
    cout << "[Step 4B] Enumerating ALL inclusion-maximal 2-sum-free basic real-rank-5 matrices with min(s,t) >= 8...\n";
    unordered_set<CanonMat, CanonMatHash> global_max_no2_ge8;
    {
        mutex m3;
        atomic<size_t> idx_atom{0};
        auto worker = [&]() {
            unordered_set<CanonMat, CanonMatHash> local_res;
            const uint32_t ALL = (1u << 31) - 1u;
            while (true) {
                size_t bi = idx_atom.fetch_add(1);
                if (bi >= basis_reps.size()) break;
                CompatGraph G = build_compat_graph(basis_reps[bi]);

                auto commonL = [&](uint32_t B_mask) {
                    uint32_t res = ALL;
                    for (uint32_t m = B_mask; m; m &= m - 1) res &= G.adjR[countr_zero(m)];
                    return res;
                };

                // Generate all sum-free R_mask >= basis_rows_mask with |R_mask| >= 8 and |R_mask^up| >= 8
                // Wait: by symmetry, we can require |R_mask| <= |C_mask|, OR just allow both and canonicalize!
                // Wait: can |R_mask| be huge? For |R_mask^up| >= 8, R_mask is inside a maximal biclique of size >= 8 x 8,
                // so |R_mask| <= 17 and |R_mask^up| <= 17!
                // To avoid redundant work, we check |R_mask| >= 8 and |C_avail| >= 8!
                // For a given R_mask (sum-free, |R_mask| >= 8, |C_avail| >= 8), enumerate ALL maximal sum-free C_mask
                // inside C_avail containing basis_cols_mask with |C_mask| >= 8, AND check if R_mask is maximal
                // sum-free inside commonL(C_mask)!
                function<void(uint32_t, uint32_t, int)> genR =
                    [&](uint32_t R_mask, uint32_t C_avail, int su) {
                    if (popcount(C_avail) < 8) return;
                    if (popcount(R_mask) >= 8) {
                        // Enumerate all maximal sum-free subsets C of C_avail containing basis_cols_mask with |C| >= 8
                        uint32_t extra_c = C_avail ^ G.basis_cols_mask;
                        int avail[31], na = 0;
                        for (uint32_t m = extra_c; m; m &= m - 1) avail[na++] = countr_zero(m);

                        function<void(int, uint32_t)> genC_max = [&](int ci, uint32_t C_mask) {
                            // Prune if even adding all remaining can't reach 8
                            if (popcount(C_mask) + (na - ci) < 8) return;
                            if (ci == na) {
                                if (popcount(C_mask) < 8) return;
                                // Verify C_mask is maximal sum-free inside C_avail
                                for (int k = 0; k < na; ++k) {
                                    int v = avail[k];
                                    if (C_mask & (1u << v)) continue;
                                    if (!adds_2sum_31(C_mask, v)) return; // not maximal on C side!
                                }
                                // Verify R_mask is maximal sum-free inside commonL(C_mask)
                                uint32_t R_avail = commonL(C_mask);
                                uint32_t extra_r = R_avail ^ R_mask;
                                for (uint32_t m = extra_r; m; m &= m - 1) {
                                    int r = countr_zero(m);
                                    if (!adds_2sum_31(R_mask, r)) return; // not maximal on R side!
                                }
                                int sr = 0, tc = 0;
                                array<uint32_t, 31> mat{};
                                extract_submatrix(G, R_mask, C_mask, sr, tc, mat);
                                local_res.insert(canonicalize_matrix(sr, tc, mat.data()));
                                return;
                            }
                            int v = avail[ci];
                            if (!adds_2sum_31(C_mask, v)) {
                                genC_max(ci + 1, C_mask | (1u << v));
                            }
                            genC_max(ci + 1, C_mask);
                        };
                        genC_max(0, G.basis_cols_mask);
                    }
                    for (int u = su; u < 31; ++u) {
                        if (R_mask & (1u << u)) continue;
                        if (adds_2sum_31(R_mask, u)) continue;
                        uint32_t nC = C_avail & G.adjL[u];
                        if (popcount(nC) < 8) continue;
                        genR(R_mask | (1u << u), nC, u + 1);
                    }
                };
                genR(G.basis_rows_mask, ALL, 0);
            }
            lock_guard<mutex> lk(m3);
            for (const auto& m : local_res) global_max_no2_ge8.insert(m);
        };
        vector<thread> ths;
        for (int i = 0; i < nthreads; ++i) ths.emplace_back(worker);
        for (auto& th : ths) th.join();
    }

    vector<CanonMat> max_no2_ge8(global_max_no2_ge8.begin(), global_max_no2_ge8.end());
    sort(max_no2_ge8.begin(), max_no2_ge8.end());
    map<pair<int, int>, size_t> max_no2_dims;
    for (const auto& M : max_no2_ge8) {
        assert(is_basic_matrix(M.s, M.t, M.rows.data()));
        assert(!has_2sum_property(M.s, M.t, M.rows.data()));
        assert(exact_rank_bareiss(M.s, M.t, M.rows.data()) == 5);
        max_no2_dims[{M.s, M.t}]++;
    }
    cout << "  Total inclusion-maximal 2-sum-free basic real-rank-5 classes with min(s,t) >= 8: "
         << max_no2_ge8.size() << "\n";
    for (const auto& kv : max_no2_dims) {
        cout << "    " << setw(2) << kv.first.first << " x " << setw(2) << kv.first.second
             << " : " << kv.second << "\n";
    }

    // ------------------------------------------------------------------------
    // Save JSON catalogs for 8x8, 9x9, ... 2-sum-free and inclusion-maximal 2-sum-free (min>=8)
    // ------------------------------------------------------------------------
    for (int k : {8, 9, 10, 11}) {
        const auto& vec = sq_no2sum[k];
        ofstream ofs(out_dir + "/rank5_" + to_string(k) + "x" + to_string(k) + "_no2sum.json");
        ofs << "{\n";
        ofs << "  \"d\": 5,\n";
        ofs << "  \"size\": \"" << k << "x" << k << "\",\n";
        ofs << "  \"description\": \"Complete equivalence-class catalog of all " << k << "x" << k
            << " basic {0,1} matrices of real rank 5 without the 2-sum property\",\n";
        ofs << "  \"count\": " << vec.size() << ",\n";
        ofs << "  \"matrices\": [\n";
        for (size_t i = 0; i < vec.size(); ++i) {
            ofs << "    {\"id\": " << i << ", \"s\": " << k << ", \"t\": " << k
                << ", \"rows\": " << format_matrix_rows_json(vec[i]) << "}"
                << (i + 1 < vec.size() ? "," : "") << "\n";
        }
        ofs << "  ]\n}\n";
    }

    {
        ofstream ofs(out_dir + "/rank5_maximal_2sum_free_min8.json");
        ofs << "{\n";
        ofs << "  \"d\": 5,\n";
        ofs << "  \"description\": \"All inclusion-maximal 2-sum-free basic {0,1} matrices of real rank 5 with min(s,t) >= 8\",\n";
        ofs << "  \"count\": " << max_no2_ge8.size() << ",\n";
        ofs << "  \"dimension_counts\": {\n";
        size_t di = 0;
        for (const auto& kv : max_no2_dims) {
            ofs << "    \"" << kv.first.first << "x" << kv.first.second << "\": " << kv.second
                << (++di < max_no2_dims.size() ? "," : "") << "\n";
        }
        ofs << "  },\n";
        ofs << "  \"matrices\": [\n";
        for (size_t i = 0; i < max_no2_ge8.size(); ++i) {
            ofs << "    {\"id\": " << i << ", \"s\": " << int(max_no2_ge8[i].s)
                << ", \"t\": " << int(max_no2_ge8[i].t)
                << ", \"rows\": " << format_matrix_rows_json(max_no2_ge8[i]) << "}"
                << (i + 1 < max_no2_ge8.size() ? "," : "") << "\n";
        }
        ofs << "  ]\n}\n";
    }

    // Check if C8 is in sq_no2sum[8]!
    array<uint32_t, 8> C8 = {
        0b11110000, 0b01111000, 0b00111100, 0b00011110,
        0b00001111, 0b10000111, 0b11000011, 0b11100001
    };
    CanonMat C8_can = canonicalize_matrix(8, 8, C8.data());
    auto it_c8 = find(sq_no2sum[8].begin(), sq_no2sum[8].end(), C8_can);
    assert(it_c8 != sq_no2sum[8].end());
    cout << "  Confirmed: C_8 is in rank5_8x8_no2sum.json at id = "
         << (it_c8 - sq_no2sum[8].begin()) << "!\n";

    auto t1 = chrono::steady_clock::now();
    cout << "Total verification & extraction time: "
         << fixed << setprecision(3) << chrono::duration<double>(t1 - t0).count() << " s\n";
    return 0;
}
