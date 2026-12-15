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

// ============================================================================
// Exact integer linear algebra (zero floating point)
// ============================================================================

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
            int64_t cof_ij = ((i + j) & 1) ? -minor_ij : minor_ij;
            // adjugate is transpose of cofactor matrix
            adj_out[j][i] = cof_ij;
        }
    }

    // Strict self-check: B * adj == det * I and adj * B == det * I
    if (det_out != 0) {
        for (int i = 0; i < d; ++i) {
            for (int j = 0; j < d; ++j) {
                int64_t p1 = 0, p2 = 0;
                for (int k = 0; k < d; ++k) {
                    p1 += B[i][k] * adj_out[k][j];
                    p2 += adj_out[i][k] * B[k][j];
                }
                int64_t target = (i == j) ? det_out : 0;
                assert(p1 == target);
                assert(p2 == target);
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
            if (A[i][col] != 0) {
                piv = i;
                break;
            }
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
    // Check no zero rows and no duplicate rows
    for (int i = 0; i < s; ++i) {
        if (rows[i] == 0) return false;
        for (int j = i + 1; j < s; ++j) {
            if (rows[i] == rows[j]) return false;
        }
    }
    // Check no zero cols and no duplicate cols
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
        for (int k = j + 1; k < t; ++k) {
            if (cols[j] == cols[k]) return false;
        }
    }
    return true;
}

static bool has_2sum_vectors(int n, const uint32_t* vecs) {
    // Check if there exist distinct i, j, k with vecs[i] + vecs[j] == vecs[k] over Z
    // For {0,1} vectors, this is (vecs[i] & vecs[j]) == 0 && (vecs[i] | vecs[j]) == vecs[k]
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            if ((vecs[i] & vecs[j]) != 0) continue;
            uint32_t sum = vecs[i] | vecs[j];
            for (int k = 0; k < n; ++k) {
                if (vecs[k] == sum) return true;
            }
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

// ============================================================================
// Canonical Matrix representation & Exact Individualization-Refinement
// ============================================================================

struct CanonMat {
    uint8_t s = 0;
    uint8_t t = 0; // always s <= t
    array<uint32_t, 31> rows{};

    bool operator==(const CanonMat& o) const {
        if (s != o.s || t != o.t) return false;
        for (int i = 0; i < s; ++i) if (rows[i] != o.rows[i]) return false;
        return true;
    }
    bool operator<(const CanonMat& o) const {
        if (s != o.s) return s < o.s;
        if (t != o.t) return t < o.t;
        for (int i = 0; i < s; ++i) {
            if (rows[i] != o.rows[i]) return rows[i] < o.rows[i];
        }
        return false;
    }
};

struct CanonMatHash {
    size_t operator()(const CanonMat& m) const noexcept {
        uint64_t h = (uint64_t(m.s) << 8) | m.t;
        h = (h ^ 0x9e3779b97f4a7c15ULL) * 0xbf58476d1ce4e5b9ULL;
        for (int i = 0; i < m.s; ++i) {
            h ^= uint64_t(m.rows[i]) + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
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
        uint8_t nr = 0;
        uint8_t nc = 0;
        array<uint32_t, 31> R{};
        array<uint32_t, 31> C{};
    };

    struct Aut {
        array<uint8_t, 31> pR{};
        array<uint8_t, 31> pC{};
    };

    bool has_best = false;
    array<uint32_t, 31> best_mat{};
    array<uint8_t, 31> best_permR{};
    array<uint8_t, 31> best_permC{};

    // Also store first leaf to catch automorphisms quickly even before best
    bool has_first = false;
    array<uint32_t, 31> first_mat{};
    array<uint8_t, 31> first_permR{};
    array<uint8_t, 31> first_permC{};

    vector<Aut> auts;

    static int cmp_mat(int s, const array<uint32_t, 31>& a, const array<uint32_t, 31>& b) {
        for (int i = 0; i < s; ++i) {
            if (a[i] != b[i]) return (a[i] < b[i]) ? -1 : 1;
        }
        return 0;
    }

    void refine(Part& P) const {
        // Equitable refinement of bipartite ordered partition (R, C)
        // Signatures are compared lexicographically by cell popcount
        bool changed = true;
        uint8_t sigs[31][31];
        uint8_t elems[31];
        while (changed) {
            changed = false;
            // Refine R using C
            for (int a = 0; a < P.nr; ++a) {
                uint32_t cell = P.R[a];
                if ((cell & (cell - 1)) == 0) continue; // singleton
                int cnt = 0;
                uint32_t m = cell;
                while (m) {
                    int r = countr_zero(m);
                    elems[cnt] = static_cast<uint8_t>(r);
                    for (int b = 0; b < P.nc; ++b) {
                        sigs[cnt][b] = static_cast<uint8_t>(popcount(row_adj[r] & P.C[b]));
                    }
                    ++cnt;
                    m &= m - 1;
                }
                uint8_t order[31];
                for (int k = 0; k < cnt; ++k) order[k] = static_cast<uint8_t>(k);
                int nc = P.nc;
                sort(order, order + cnt, [&](uint8_t x, uint8_t y) {
                    for (int b = 0; b < nc; ++b) {
                        if (sigs[x][b] != sigs[y][b]) return sigs[x][b] < sigs[y][b];
                    }
                    return false;
                });
                // Check if actually split
                bool split = false;
                for (int k = 1; k < cnt; ++k) {
                    for (int b = 0; b < nc; ++b) {
                        if (sigs[order[k]][b] != sigs[order[k - 1]][b]) {
                            split = true;
                            break;
                        }
                    }
                    if (split) break;
                }
                if (split) {
                    uint32_t new_cells[31];
                    int nnew = 0;
                    new_cells[0] = (1u << elems[order[0]]);
                    for (int k = 1; k < cnt; ++k) {
                        bool same = true;
                        for (int b = 0; b < nc; ++b) {
                            if (sigs[order[k]][b] != sigs[order[k - 1]][b]) {
                                same = false;
                                break;
                            }
                        }
                        if (same) {
                            new_cells[nnew] |= (1u << elems[order[k]]);
                        } else {
                            new_cells[++nnew] = (1u << elems[order[k]]);
                        }
                    }
                    ++nnew;
                    // Insert new_cells replacing P.R[a]
                    int extra = nnew - 1;
                    for (int k = P.nr - 1; k > a; --k) P.R[k + extra] = P.R[k];
                    for (int k = 0; k < nnew; ++k) P.R[a + k] = new_cells[k];
                    P.nr += extra;
                    a += extra;
                    changed = true;
                }
            }
            // Refine C using R
            for (int b = 0; b < P.nc; ++b) {
                uint32_t cell = P.C[b];
                if ((cell & (cell - 1)) == 0) continue; // singleton
                int cnt = 0;
                uint32_t m = cell;
                while (m) {
                    int c = countr_zero(m);
                    elems[cnt] = static_cast<uint8_t>(c);
                    for (int a = 0; a < P.nr; ++a) {
                        sigs[cnt][a] = static_cast<uint8_t>(popcount(col_adj[c] & P.R[a]));
                    }
                    ++cnt;
                    m &= m - 1;
                }
                uint8_t order[31];
                for (int k = 0; k < cnt; ++k) order[k] = static_cast<uint8_t>(k);
                int nr = P.nr;
                sort(order, order + cnt, [&](uint8_t x, uint8_t y) {
                    for (int a = 0; a < nr; ++a) {
                        if (sigs[x][a] != sigs[y][a]) return sigs[x][a] < sigs[y][a];
                    }
                    return false;
                });
                bool split = false;
                for (int k = 1; k < cnt; ++k) {
                    for (int a = 0; a < nr; ++a) {
                        if (sigs[order[k]][a] != sigs[order[k - 1]][a]) {
                            split = true;
                            break;
                        }
                    }
                    if (split) break;
                }
                if (split) {
                    uint32_t new_cells[31];
                    int nnew = 0;
                    new_cells[0] = (1u << elems[order[0]]);
                    for (int k = 1; k < cnt; ++k) {
                        bool same = true;
                        for (int a = 0; a < nr; ++a) {
                            if (sigs[order[k]][a] != sigs[order[k - 1]][a]) {
                                same = false;
                                break;
                            }
                        }
                        if (same) {
                            new_cells[nnew] |= (1u << elems[order[k]]);
                        } else {
                            new_cells[++nnew] = (1u << elems[order[k]]);
                        }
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

    // Check if every leaf under P is guaranteed strictly greater than best_mat
    // Leaf encoding: row a has bit (t - 1 - pos_col) = M[r_a, c_pos_col], so MSB is col 0!
    // Comparing row_val[a] as integer is EXACTLY lexicographic on (row 0 col 0, row 0 col 1, ..., row s-1 col t-1).
    bool can_prune_by_best(const Part& P) const {
        if (!has_best) return false;
        int row_pos = 0;
        for (int a = 0; a < P.nr; ++a) {
            uint32_t rcell = P.R[a];
            if ((rcell & (rcell - 1)) != 0) {
                // Non-singleton row cell: check if all rows in rcell have uniform bits in C_b?
                // Even simpler: stop at first non-singleton row cell (exact & fast).
                return false;
            }
            int r = countr_zero(rcell);
            uint32_t radj = row_adj[r];
            uint32_t best_r = best_mat[row_pos];
            int col_pos = 0;
            for (int b = 0; b < P.nc; ++b) {
                uint32_t ccell = P.C[b];
                int csz = popcount(ccell);
                int ones = popcount(radj & ccell);
                if (ones == 0) {
                    // All bits in [col_pos, col_pos + csz - 1] are 0
                    for (int k = 0; k < csz; ++k) {
                        uint32_t bbit = (best_r >> (t - 1 - (col_pos + k))) & 1u;
                        if (0u < bbit) return false; // strictly better!
                    }
                } else if (ones == csz) {
                    // All bits in [col_pos, col_pos + csz - 1] are 1
                    for (int k = 0; k < csz; ++k) {
                        uint32_t bbit = (best_r >> (t - 1 - (col_pos + k))) & 1u;
                        if (1u > bbit) return true; // strictly worse -> PRUNE!
                    }
                } else {
                    // Mixed bits inside this column cell -> cannot decide further along this row
                    // Wait: best possible value in this cell puts all 0s first, then all 1s!
                    // Even stronger exact lower bound on this row:
                    // minimum possible bits in this cell are (csz - ones) zeros followed by (ones) ones!
                    int zeros = csz - ones;
                    for (int k = 0; k < csz; ++k) {
                        uint32_t min_bit = (k < zeros) ? 0u : 1u;
                        uint32_t bbit = (best_r >> (t - 1 - (col_pos + k))) & 1u;
                        if (min_bit < bbit) return false;
                        if (min_bit > bbit) return true;
                    }
                    // Even if min_bit == bbit across this cell, a leaf could tie here and still vary later,
                    // wait: if all cells of this row give min_bit == bbit, could we continue?
                    // Only if the cell actually had no freedom! Here it has freedom so stop checking after mixed cell.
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
        for (int a = 0; a < s; ++a) {
            g.pR[refR[a]] = curR[a];
            if (refR[a] != curR[a]) is_id = false;
        }
        for (int b = 0; b < t; ++b) {
            g.pC[refC[b]] = curC[b];
            if (refC[b] != curC[b]) is_id = false;
        }
        if (is_id) return;
        // Verify genuine automorphism
        for (int i = 0; i < s; ++i) {
            for (int j = 0; j < t; ++j) {
                uint32_t b1 = (row_adj[i] >> j) & 1u;
                uint32_t b2 = (row_adj[g.pR[i]] >> g.pC[j]) & 1u;
                assert(b1 == b2);
            }
        }
        if (auts.size() < 256) auts.push_back(g);
    }

    void dfs(Part P) {
        refine(P);
        if (can_prune_by_best(P)) return;

        // Check if discrete
        if (P.nr == s && P.nc == t) {
            array<uint8_t, 31> permR{}, permC{};
            for (int a = 0; a < s; ++a) permR[a] = static_cast<uint8_t>(countr_zero(P.R[a]));
            for (int b = 0; b < t; ++b) permC[b] = static_cast<uint8_t>(countr_zero(P.C[b]));

            array<uint32_t, 31> mat{};
            for (int a = 0; a < s; ++a) {
                uint32_t r = row_adj[permR[a]];
                uint32_t val = 0;
                for (int b = 0; b < t; ++b) {
                    if ((r >> permC[b]) & 1u) {
                        val |= (1u << (t - 1 - b));
                    }
                }
                mat[a] = val;
            }

            if (!has_first) {
                has_first = true;
                first_mat = mat;
                first_permR = permR;
                first_permC = permC;
            } else if (cmp_mat(s, mat, first_mat) == 0) {
                record_aut(first_permR, first_permC, permR, permC);
            }

            if (!has_best) {
                has_best = true;
                best_mat = mat;
                best_permR = permR;
                best_permC = permC;
            } else {
                int c = cmp_mat(s, mat, best_mat);
                if (c < 0) {
                    best_mat = mat;
                    best_permR = permR;
                    best_permC = permC;
                } else if (c == 0) {
                    record_aut(best_permR, best_permC, permR, permC);
                }
            }
            return;
        }

        // Select invariant target cell: smallest non-singleton cell (rows first on tie)
        bool target_is_row = true;
        int target_idx = -1;
        int best_sz = 100;
        for (int a = 0; a < P.nr; ++a) {
            int sz = popcount(P.R[a]);
            if (sz > 1 && sz < best_sz) {
                best_sz = sz;
                target_is_row = true;
                target_idx = a;
            }
        }
        for (int b = 0; b < P.nc; ++b) {
            int sz = popcount(P.C[b]);
            if (sz > 1 && sz < best_sz) {
                best_sz = sz;
                target_is_row = false;
                target_idx = b;
            }
        }
        assert(target_idx != -1);

        // Precompute cell ids for automorphism stabilizer check
        uint8_t cellR[31], cellC[31];
        for (int a = 0; a < P.nr; ++a) {
            uint32_t m = P.R[a];
            while (m) { cellR[countr_zero(m)] = static_cast<uint8_t>(a); m &= m - 1; }
        }
        for (int b = 0; b < P.nc; ++b) {
            uint32_t m = P.C[b];
            while (m) { cellC[countr_zero(m)] = static_cast<uint8_t>(b); m &= m - 1; }
        }

        uint32_t target_mask = target_is_row ? P.R[target_idx] : P.C[target_idx];
        uint32_t skipped = 0;
        uint32_t iter = target_mask;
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

            // Close skipped under all discovered automorphisms preserving P cellwise
            skipped |= (1u << x);
            if (!auts.empty()) {
                bool expanded = true;
                while (expanded) {
                    expanded = false;
                    for (const auto& g : auts) {
                        bool ok = true;
                        for (int i = 0; i < s; ++i) {
                            if (cellR[g.pR[i]] != cellR[i]) { ok = false; break; }
                        }
                        if (!ok) continue;
                        for (int j = 0; j < t; ++j) {
                            if (cellC[g.pC[j]] != cellC[j]) { ok = false; break; }
                        }
                        if (!ok) continue;
                        uint32_t cur = skipped;
                        while (cur) {
                            int v = countr_zero(cur);
                            cur &= cur - 1;
                            int img = target_is_row ? g.pR[v] : g.pC[v];
                            if (!(skipped & (1u << img))) {
                                skipped |= (1u << img);
                                expanded = true;
                            }
                        }
                    }
                }
            }
        }
    }

    array<uint32_t, 31> run(int s_in, int t_in, const uint32_t* rows) {
        s = s_in;
        t = t_in;
        row_adj.fill(0);
        col_adj.fill(0);
        for (int i = 0; i < s; ++i) {
            row_adj[i] = rows[i];
            uint32_t m = rows[i];
            while (m) {
                int j = countr_zero(m);
                col_adj[j] |= (1u << i);
                m &= m - 1;
            }
        }
        has_best = false;
        has_first = false;
        auts.clear();

        Part root;
        root.nr = 1;
        root.nc = 1;
        root.R[0] = (1u << s) - 1u;
        root.C[0] = (1u << t) - 1u;
        dfs(root);
        assert(has_best);
        return best_mat;
    }
};

static CanonMat canonicalize_matrix(int s, int t, const uint32_t* rows) {
    RectCanonicalizer rc;
    auto build_transpose = [&](int sr, const uint32_t* r, array<uint32_t, 31>& out) {
        out.fill(0);
        for (int i = 0; i < sr; ++i) {
            uint32_t m = r[i];
            while (m) {
                int j = countr_zero(m);
                out[j] |= (1u << i);
                m &= m - 1;
            }
        }
    };

    CanonMat res;
    if (s < t) {
        res.s = static_cast<uint8_t>(s);
        res.t = static_cast<uint8_t>(t);
        res.rows = rc.run(s, t, rows);
    } else if (s > t) {
        array<uint32_t, 31> tr{};
        build_transpose(s, rows, tr);
        res.s = static_cast<uint8_t>(t);
        res.t = static_cast<uint8_t>(s);
        res.rows = rc.run(t, s, tr.data());
    } else {
        auto m1 = rc.run(s, t, rows);
        array<uint32_t, 31> tr{};
        build_transpose(s, rows, tr);
        auto m2 = rc.run(s, t, tr.data());
        res.s = static_cast<uint8_t>(s);
        res.t = static_cast<uint8_t>(t);
        res.rows = (RectCanonicalizer::cmp_mat(s, m1, m2) <= 0) ? m1 : m2;
    }
    return res;
}

// ============================================================================
// Step 2: Exact enumeration of ALL nonsingular d x d {0,1} classes
// ============================================================================

struct BasisClass {
    uint64_t code; // packed canonical rows
    array<uint32_t, 5> rows{};
    int64_t det = 0;
    uint64_t stab_size = 0;
    uint64_t hits_unordered = 0;
    uint64_t orbit_ordered = 0;
};

static uint64_t pack_d_rows(int d, const array<uint32_t, 5>& r) {
    uint64_t code = 0;
    for (int i = 0; i < d; ++i) {
        code = (code << d) | r[i];
    }
    return code;
}

static void canonicalize_basis_exact(int d, const array<uint32_t, 5>& rows,
                                     uint64_t& min_code, array<uint32_t, 5>& min_rows,
                                     uint64_t& stab_out) {
    // Brute-force all d! col permutations on rows and transpose(rows)
    array<uint32_t, 5> tr{};
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            if ((rows[i] >> j) & 1u) tr[j] |= (1u << i);

    min_code = UINT64_MAX;
    uint64_t self_code = pack_d_rows(d, rows); // assuming rows is sorted
    stab_out = 0;

    auto eval_orient = [&](const array<uint32_t, 5>& src) {
        array<int, 5> p = {0, 1, 2, 3, 4};
        do {
            array<uint32_t, 5> cur{};
            for (int i = 0; i < d; ++i) {
                uint32_t v = 0;
                uint32_t r = src[i];
                for (int j = 0; j < d; ++j) {
                    if ((r >> p[j]) & 1u) v |= (1u << j);
                }
                cur[i] = v;
            }
            sort(cur.begin(), cur.begin() + d);
            uint64_t c = pack_d_rows(d, cur);
            if (c < min_code) {
                min_code = c;
                min_rows = cur;
            }
            if (c == self_code) {
                ++stab_out;
            }
        } while (next_permutation(p.begin(), p.begin() + d));
    };

    eval_orient(rows);
    eval_orient(tr);
}

static vector<BasisClass> enumerate_nonsingular_classes(int d, uint64_t& total_nonsing_ordered) {
    int max_vec = (1 << d) - 1;
    uint64_t fact = 1;
    for (int i = 2; i <= d; ++i) fact *= i;

    unordered_map<uint64_t, BasisClass> classes;
    uint64_t nonsing_unordered = 0;

    array<uint32_t, 5> cur{};
    function<void(int, int)> gen = [&](int idx, int start_val) {
        if (idx == d) {
            int64_t B[5][5] = {};
            for (int i = 0; i < d; ++i)
                for (int j = 0; j < d; ++j)
                    B[i][j] = (cur[i] >> j) & 1;
            int64_t det = exact_det_small(d, B);
            if (det == 0) return;

            ++nonsing_unordered;
            uint64_t min_code = 0, stab_dummy = 0;
            array<uint32_t, 5> min_rows{};
            canonicalize_basis_exact(d, cur, min_code, min_rows, stab_dummy);

            auto it = classes.find(min_code);
            if (it == classes.end()) {
                BasisClass bc;
                bc.code = min_code;
                bc.rows = min_rows;
                int64_t Bmin[5][5] = {};
                for (int i = 0; i < d; ++i)
                    for (int j = 0; j < d; ++j)
                        Bmin[i][j] = (min_rows[i] >> j) & 1;
                bc.det = llabs(exact_det_small(d, Bmin));
                uint64_t dummy_code = 0;
                array<uint32_t, 5> dummy_rows{};
                canonicalize_basis_exact(d, min_rows, dummy_code, dummy_rows, bc.stab_size);
                assert(dummy_code == min_code);
                bc.hits_unordered = 1;
                bc.orbit_ordered = (2 * fact * fact) / bc.stab_size;
                assert((2 * fact * fact) % bc.stab_size == 0);
                classes.emplace(min_code, bc);
            } else {
                it->second.hits_unordered++;
            }
            return;
        }
        for (int v = start_val; v <= max_vec - (d - 1 - idx); ++v) {
            cur[idx] = static_cast<uint32_t>(v);
            gen(idx + 1, v + 1);
        }
    };

    gen(0, 1);

    total_nonsing_ordered = nonsing_unordered * fact;
    vector<BasisClass> result;
    result.reserve(classes.size());
    uint64_t sum_orbits = 0;
    for (auto& kv : classes) {
        auto& bc = kv.second;
        // Exact per-class orbit-stabilizer identity check!
        assert(bc.hits_unordered * bc.stab_size == 2 * fact);
        assert(bc.hits_unordered * fact == bc.orbit_ordered);
        sum_orbits += bc.orbit_ordered;
        result.push_back(bc);
    }
    assert(sum_orbits == total_nonsing_ordered);
    sort(result.begin(), result.end(), [](const BasisClass& a, const BasisClass& b) {
        return a.code < b.code;
    });
    return result;
}

// ============================================================================
// Step 3: Build exact G(B) & CbO Maximal Biclique Enumeration
// ============================================================================

struct CompatGraph {
    int d;
    int n; // 2^d - 1
    uint32_t basis_rows_mask = 0; // bit (r - 1) for r in R_B
    uint32_t basis_cols_mask = 0; // bit (c - 1) for c in C_B
    array<uint32_t, 31> adjL{};   // adjL[r-1] = bitmask of c-1 where r^T B^-1 c in {0, 1}
    array<uint32_t, 31> adjR{};   // adjR[c-1] = bitmask of r-1
    array<uint32_t, 31> val_mat{}; // bit (c-1) of val_mat[r-1] is 1 iff r^T B^-1 c == 1
};

static CompatGraph build_compat_graph(int d, const array<uint32_t, 5>& B_rows) {
    CompatGraph G;
    G.d = d;
    G.n = (1 << d) - 1;

    int64_t detB = 0;
    int64_t adjB[5][5] = {};
    exact_det_and_adj(d, B_rows.data(), detB, adjB);
    assert(detB != 0);

    // Identify basis rows and basis columns as 1..(2^d-1)
    array<uint32_t, 5> B_cols{};
    for (int i = 0; i < d; ++i) {
        G.basis_rows_mask |= (1u << (B_rows[i] - 1));
        for (int j = 0; j < d; ++j) {
            if ((B_rows[i] >> j) & 1u) B_cols[j] |= (1u << i);
        }
    }
    for (int j = 0; j < d; ++j) {
        G.basis_cols_mask |= (1u << (B_cols[j] - 1));
    }
    assert(popcount(G.basis_rows_mask) == d);
    assert(popcount(G.basis_cols_mask) == d);

    // Precompute w[r] = r^T * adj(B) (d-vector of int64_t) for r = 1..n
    int64_t rAdj[31][5] = {};
    for (int r = 1; r <= G.n; ++r) {
        for (int j = 0; j < d; ++j) {
            int64_t sum = 0;
            for (int i = 0; i < d; ++i) {
                if ((r >> i) & 1) sum += adjB[i][j];
            }
            rAdj[r - 1][j] = sum;
        }
    }

    for (int r = 1; r <= G.n; ++r) {
        uint32_t mask_compat = 0;
        uint32_t mask_ones = 0;
        for (int c = 1; c <= G.n; ++c) {
            int64_t v = 0;
            for (int j = 0; j < d; ++j) {
                if ((c >> j) & 1) v += rAdj[r - 1][j];
            }
            if (v == 0) {
                mask_compat |= (1u << (c - 1));
            } else if (v == detB) {
                mask_compat |= (1u << (c - 1));
                mask_ones |= (1u << (c - 1));
            }
        }
        G.adjL[r - 1] = mask_compat;
        G.val_mat[r - 1] = mask_ones;
    }

    for (int c = 0; c < G.n; ++c) {
        uint32_t m = 0;
        for (int r = 0; r < G.n; ++r) {
            if ((G.adjL[r] >> c) & 1u) m |= (1u << r);
        }
        G.adjR[c] = m;
    }

    // Strict assertions: universal vertices are EXACTLY basis_rows_mask and basis_cols_mask
    uint32_t ALL = (1u << G.n) - 1u;
    uint32_t univL = 0, univR = 0;
    for (int r = 0; r < G.n; ++r) if (G.adjL[r] == ALL) univL |= (1u << r);
    for (int c = 0; c < G.n; ++c) if (G.adjR[c] == ALL) univR |= (1u << c);
    assert(univL == G.basis_rows_mask);
    assert(univR == G.basis_cols_mask);

    return G;
}

static void extract_submatrix(const CompatGraph& G, uint32_t R_mask, uint32_t C_mask,
                              int& s_out, int& t_out, array<uint32_t, 31>& rows_out) {
    int col_ids[31];
    t_out = 0;
    uint32_t cm = C_mask;
    while (cm) {
        col_ids[t_out++] = countr_zero(cm);
        cm &= cm - 1;
    }
    s_out = 0;
    rows_out.fill(0);
    uint32_t rm = R_mask;
    while (rm) {
        int r = countr_zero(rm);
        rm &= rm - 1;
        // Verify every edge (r, c) is compatible!
        assert((G.adjL[r] & C_mask) == C_mask);
        uint32_t vrow = G.val_mat[r];
        uint32_t packed = 0;
        for (int j = 0; j < t_out; ++j) {
            if ((vrow >> col_ids[j]) & 1u) packed |= (1u << j);
        }
        rows_out[s_out++] = packed;
    }
}

static void enumerate_maximal_bicliques_cbo(
    const CompatGraph& G,
    const function<void(uint32_t, uint32_t)>& callback) {

    const int n = G.n;
    const uint32_t ALL = (1u << n) - 1u;

    auto commonL = [&](uint32_t B_mask) -> uint32_t {
        uint32_t res = ALL;
        while (B_mask) {
            int c = countr_zero(B_mask);
            res &= G.adjR[c];
            B_mask &= B_mask - 1;
        }
        return res;
    };

    function<void(uint32_t, uint32_t, int)> cbo = [&](uint32_t A, uint32_t B, int start_u) {
        callback(A, B);
        for (int u = start_u; u < n; ++u) {
            if (A & (1u << u)) continue;
            uint32_t B_new = B & G.adjL[u];
            uint32_t A_new = commonL(B_new);
            uint32_t added = A_new ^ A;
            uint32_t before_u = (u == 0) ? 0u : ((1u << u) - 1u);
            if ((added & before_u) != 0) continue; // non-canonical
            cbo(A_new, B_new, u + 1);
        }
    };

    uint32_t A0 = G.basis_rows_mask;
    uint32_t B0 = ALL;
    cbo(A0, B0, 0);
}

// ============================================================================
// Self-test for canonicalizer
// ============================================================================

static void run_selftest() {
    cout << "Running canonicalizer invariance self-test...\n";
    mt19937_64 rng(42);
    // Test matrices: C4, C6, C8, A1/A2/A3 from d=4, 5x31 full, and random basic matrices
    vector<pair<pair<int, int>, vector<uint32_t>>> tests;

    // 1. C4
    tests.push_back({{4, 4}, {0b0011, 0b0110, 0b1100, 0b1001}});
    // 2. C6
    tests.push_back({{6, 6}, {0b000111, 0b001110, 0b011100, 0b111000, 0b110001, 0b100011}});
    // 3. C8
    tests.push_back({{8, 8}, {0b00001111, 0b00011110, 0b00111100, 0b01111000,
                              0b11110000, 0b11100001, 0b11000011, 0b10000111}});
    // 4. 5x31 full
    {
        vector<uint32_t> m(5, 0);
        for (int c = 1; c <= 31; ++c)
            for (int r = 0; r < 5; ++r)
                if ((c >> r) & 1) m[r] |= (1u << (c - 1));
        tests.push_back({{5, 31}, m});
    }
    // 5. Random rectangular and square matrices
    for (int trial = 0; trial < 20; ++trial) {
        int s = 5 + (trial % 7);
        int t = 5 + ((trial * 3) % 9);
        vector<uint32_t> m(s, 0);
        for (int i = 0; i < s; ++i)
            for (int j = 0; j < t; ++j)
                if (rng() & 1) m[i] |= (1u << j);
        tests.push_back({{s, t}, m});
    }

    for (size_t ti = 0; ti < tests.size(); ++ti) {
        int s = tests[ti].first.first;
        int t = tests[ti].first.second;
        const auto& base = tests[ti].second;
        CanonMat ref = canonicalize_matrix(s, t, base.data());

        for (int rep = 0; rep < 50; ++rep) {
            vector<int> rp(s), cp(t);
            iota(rp.begin(), rp.end(), 0);
            iota(cp.begin(), cp.end(), 0);
            shuffle(rp.begin(), rp.end(), rng);
            shuffle(cp.begin(), cp.end(), rng);
            bool do_tr = (rng() & 1);

            int ns = do_tr ? t : s;
            int nt = do_tr ? s : t;
            vector<uint32_t> perm_m(ns, 0);
            for (int i = 0; i < s; ++i) {
                for (int j = 0; j < t; ++j) {
                    if ((base[i] >> j) & 1u) {
                        int ni = rp[i], nj = cp[j];
                        if (do_tr) swap(ni, nj);
                        perm_m[ni] |= (1u << nj);
                    }
                }
            }
            CanonMat got = canonicalize_matrix(ns, nt, perm_m.data());
            assert(got == ref);
        }
    }
    cout << "Canonicalizer self-test PASSED (24 matrices x 50 random perm/transpose trials = 1200/1200 exact matches)!\n";
}

// ============================================================================
// Helper: enumerate all s0 x t0 (optionally 2-sum-free) basic submatrices
// from maximal basic matrices
// ============================================================================

static vector<CanonMat> extract_fixed_size_from_maximals(
    int d, int s0, int t0, bool require_2sum_free,
    const vector<CanonMat>& maximals) {

    unordered_set<CanonMat, CanonMatHash> found;

    auto process_orient = [&](int s, int t, const uint32_t* rows) {
        if (s < s0 || t < t0) return;

        // Precompute valid s0-subsets of rows (if require_2sum_free, filter out row 2-sums)
        // First build bitmasks of triples (i, j, k) with rows[i] + rows[j] == rows[k]
        vector<uint32_t> bad_row_triples;
        if (require_2sum_free) {
            for (int i = 0; i < s; ++i)
                for (int j = i + 1; j < s; ++j) {
                    if ((rows[i] & rows[j]) != 0) continue;
                    uint32_t sum = rows[i] | rows[j];
                    for (int k = 0; k < s; ++k)
                        if (rows[k] == sum)
                            bad_row_triples.push_back((1u << i) | (1u << j) | (1u << k));
                }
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
        vector<uint32_t> bad_col_triples;
        if (require_2sum_free) {
            for (int i = 0; i < t; ++i)
                for (int j = i + 1; j < t; ++j) {
                    if ((cols[i] & cols[j]) != 0) continue;
                    uint32_t sum = cols[i] | cols[j];
                    for (int k = 0; k < t; ++k)
                        if (cols[k] == sum)
                            bad_col_triples.push_back((1u << i) | (1u << j) | (1u << k));
                }
        }

        // Generate valid row subsets of size s0
        vector<uint32_t> good_rmasks;
        {
            function<void(int, int, uint32_t)> genR = [&](int idx, int chosen, uint32_t mask) {
                if (chosen == s0) {
                    good_rmasks.push_back(mask);
                    return;
                }
                if (s - idx < s0 - chosen) return;
                // Try picking idx
                uint32_t nmask = mask | (1u << idx);
                bool ok = true;
                for (uint32_t tri : bad_row_triples) {
                    if ((nmask & tri) == tri) { ok = false; break; }
                }
                if (ok) genR(idx + 1, chosen + 1, nmask);
                genR(idx + 1, chosen, mask);
            };
            genR(0, 0, 0);
        }
        if (good_rmasks.empty()) return;

        // Generate valid col subsets of size t0
        vector<uint32_t> good_cmasks;
        {
            function<void(int, int, uint32_t)> genC = [&](int idx, int chosen, uint32_t mask) {
                if (chosen == t0) {
                    good_cmasks.push_back(mask);
                    return;
                }
                if (t - idx < t0 - chosen) return;
                uint32_t nmask = mask | (1u << idx);
                bool ok = true;
                for (uint32_t tri : bad_col_triples) {
                    if ((nmask & tri) == tri) { ok = false; break; }
                }
                if (ok) genC(idx + 1, chosen + 1, nmask);
                genC(idx + 1, chosen, mask);
            };
            genC(0, 0, 0);
        }
        if (good_cmasks.empty()) return;

        for (uint32_t rm : good_rmasks) {
            int r_ids[31], nr = 0;
            uint32_t tmp = rm;
            while (tmp) { r_ids[nr++] = countr_zero(tmp); tmp &= tmp - 1; }

            for (uint32_t cm : good_cmasks) {
                int c_ids[31], nc = 0;
                uint32_t tmpc = cm;
                while (tmpc) { c_ids[nc++] = countr_zero(tmpc); tmpc &= tmpc - 1; }

                uint32_t sub[31] = {};
                for (int i = 0; i < s0; ++i) {
                    uint32_t orig_r = rows[r_ids[i]];
                    uint32_t packed = 0;
                    for (int j = 0; j < t0; ++j) {
                        if ((orig_r >> c_ids[j]) & 1u) packed |= (1u << j);
                    }
                    sub[i] = packed;
                }

                // Quick basicness check before rank
                if (!is_basic_matrix(s0, t0, sub)) continue;
                if (require_2sum_free && has_2sum_property(s0, t0, sub)) continue;
                if (exact_rank_bareiss(s0, t0, sub) != d) continue;

                found.insert(canonicalize_matrix(s0, t0, sub));
            }
        }
    };

    for (const auto& M : maximals) {
        process_orient(M.s, M.t, M.rows.data());
        if (M.s != M.t && s0 != t0) {
            // Also check transpose orientation
            array<uint32_t, 31> tr{};
            for (int i = 0; i < M.s; ++i) {
                uint32_t m = M.rows[i];
                while (m) {
                    int j = countr_zero(m);
                    tr[j] |= (1u << i);
                    m &= m - 1;
                }
            }
            process_orient(M.t, M.s, tr.data());
        }
    }

    vector<CanonMat> out(found.begin(), found.end());
    sort(out.begin(), out.end());
    return out;
}

// ============================================================================
// Direct G(B) enumeration of fixed-size (s0 x t0) 2-sum-free basic matrices
// (Independent cross-check against Method 1!)
// ============================================================================

static vector<CanonMat> enumerate_fixed_size_direct_GB(
    int d, int s0, int t0, bool require_2sum_free,
    const vector<BasisClass>& basis_classes) {

    unordered_set<CanonMat, CanonMatHash> global_found;
    mutex mtx;
    atomic<size_t> next_idx{0};
    int nthreads = max(1u, thread::hardware_concurrency());

    // Precompute sum triples in 1..(2^d-1): bitmask of {a-1, b-1, c-1} where a+b==c
    int n = (1 << d) - 1;
    vector<uint32_t> sum_triples;
    if (require_2sum_free) {
        for (int a = 1; a <= n; ++a) {
            for (int b = a + 1; b <= n; ++b) {
                if ((a & b) != 0) continue;
                int c = a | b;
                sum_triples.push_back((1u << (a - 1)) | (1u << (b - 1)) | (1u << (c - 1)));
            }
        }
    }

    // For each vertex v in 0..n-1, list of pairs (x, y) such that {v, x, y} is a sum triple
    vector<vector<uint32_t>> triples_with(n);
    for (uint32_t tri : sum_triples) {
        uint32_t m = tri;
        while (m) {
            int v = countr_zero(m);
            triples_with[v].push_back(tri ^ (1u << v));
            m &= m - 1;
        }
    }

    auto adds_2sum = [&](uint32_t cur_mask, int v) -> bool {
        if (!require_2sum_free) return false;
        for (uint32_t pair_mask : triples_with[v]) {
            if ((cur_mask & pair_mask) == pair_mask) return true;
        }
        return false;
    };

    auto worker = [&]() {
        unordered_set<CanonMat, CanonMatHash> local_found;
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= basis_classes.size()) break;

            CompatGraph G = build_compat_graph(d, basis_classes[idx].rows);

            // Search for R_mask of size s0 containing basis_rows_mask such that |R_mask^up| >= t0
            // and then pick C_mask of size t0 inside R_mask^up containing basis_cols_mask.
            // To avoid duplicates of orientation when s0 != t0, try both (s0, t0) and (t0, s0).
            auto search_pair = [&](int rs, int cs) {
                uint32_t ALL = (1u << n) - 1u;
                function<void(uint32_t, uint32_t, int, int)> genR =
                    [&](uint32_t R_mask, uint32_t C_avail, int r_cnt, int start_u) {
                    if (popcount(C_avail) < cs) return;
                    if (r_cnt == rs) {
                        // Now choose cs - d extra cols from C_avail \ basis_cols_mask
                        uint32_t extra_c = C_avail ^ G.basis_cols_mask;
                        int need_c = cs - d;
                        int avail_list[31], na = 0;
                        uint32_t tmp = extra_c;
                        while (tmp) { avail_list[na++] = countr_zero(tmp); tmp &= tmp - 1; }

                        function<void(int, int, uint32_t)> genC =
                            [&](int ci, int chosen, uint32_t C_mask) {
                            if (chosen == need_c) {
                                int sr = 0, tc = 0;
                                array<uint32_t, 31> mat{};
                                extract_submatrix(G, R_mask, C_mask, sr, tc, mat);
                                assert(sr == rs && tc == cs);
                                local_found.insert(canonicalize_matrix(sr, tc, mat.data()));
                                return;
                            }
                            if (na - ci < need_c - chosen) return;
                            int v = avail_list[ci];
                            if (!adds_2sum(C_mask, v)) {
                                genC(ci + 1, chosen + 1, C_mask | (1u << v));
                            }
                            genC(ci + 1, chosen, C_mask);
                        };
                        genC(0, 0, G.basis_cols_mask);
                        return;
                    }
                    int need_r = rs - r_cnt;
                    // Count remaining valid candidates >= start_u
                    for (int u = start_u; u <= n - need_r; ++u) {
                        if (R_mask & (1u << u)) continue;
                        if (adds_2sum(R_mask, u)) continue;
                        uint32_t nC = C_avail & G.adjL[u];
                        if (popcount(nC) < cs) continue;
                        genR(R_mask | (1u << u), nC, r_cnt + 1, u + 1);
                    }
                };
                genR(G.basis_rows_mask, ALL, d, 0);
            };

            search_pair(s0, t0);
            if (s0 != t0) search_pair(t0, s0);
        }
        lock_guard<mutex> lk(mtx);
        for (const auto& m : local_found) global_found.insert(m);
    };

    vector<thread> threads;
    for (int i = 0; i < nthreads; ++i) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    vector<CanonMat> out(global_found.begin(), global_found.end());
    sort(out.begin(), out.end());
    return out;
}

// ============================================================================
// JSON / text formatting helpers
// ============================================================================

static string format_matrix_rows_json(const CanonMat& M) {
    ostringstream oss;
    oss << "[";
    for (int i = 0; i < M.s; ++i) {
        if (i) oss << ",";
        oss << "\"";
        for (int j = 0; j < M.t; ++j) {
            oss << (((M.rows[i] >> (M.t - 1 - j)) & 1u) ? '1' : '0');
        }
        oss << "\"";
    }
    oss << "]";
    return oss.str();
}

static void print_matrix_pretty(ostream& os, const CanonMat& M) {
    for (int i = 0; i < M.s; ++i) {
        for (int j = 0; j < M.t; ++j) {
            if (j) os << ' ';
            os << (((M.rows[i] >> (M.t - 1 - j)) & 1u) ? '1' : '0');
        }
        os << '\n';
    }
}

// ============================================================================
// Main pipeline for rank d
// ============================================================================

static void run_rank(int d, const string& out_dir) {
    auto t0 = chrono::steady_clock::now();
    cout << "====================================================================\n";
    cout << "EXACT CLASSIFICATION FOR REAL RANK d = " << d << "\n";
    cout << "====================================================================\n";

    // Step 1: Enumerate all nonsingular d x d classes
    uint64_t total_nonsing_ordered = 0;
    auto basis_classes = enumerate_nonsingular_classes(d, total_nonsing_ordered);
    auto t1 = chrono::steady_clock::now();
    double dt1 = chrono::duration<double>(t1 - t0).count();

    cout << "[Step 1] Nonsingular " << d << "x" << d << " {0,1} matrices:\n";
    cout << "  Total ordered nonsingular matrices = " << total_nonsing_ordered << "\n";
    cout << "  Equivalence classes (row/col perm & transpose) = " << basis_classes.size() << "\n";
    cout << "  Orbit-stabilizer check: PASSED for all " << basis_classes.size() << " classes!\n";
    cout << "  Elapsed: " << fixed << setprecision(3) << dt1 << " s\n";

    // Det distribution
    map<int64_t, size_t> det_hist;
    for (const auto& bc : basis_classes) det_hist[bc.det]++;
    cout << "  |det(B)| distribution across classes: ";
    for (const auto& kv : det_hist) cout << "|" << kv.first << "|:" << kv.second << " ";
    cout << "\n";

    // Step 2: Parallel CbO over all basis classes
    unordered_set<CanonMat, CanonMatHash> global_maximals;
    mutex mtx;
    atomic<size_t> next_idx{0};
    atomic<uint64_t> total_raw_bicliques{0};
    atomic<size_t> done_classes{0};

    int nthreads = max(1u, thread::hardware_concurrency());
    cout << "[Step 2] Running exact G(B) + CbO maximal biclique enumeration on "
         << nthreads << " threads...\n" << flush;

    auto worker = [&]() {
        unordered_set<CanonMat, CanonMatHash> local_maximals;
        uint64_t local_bicliques = 0;
        while (true) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= basis_classes.size()) break;

            CompatGraph G = build_compat_graph(d, basis_classes[idx].rows);
            enumerate_maximal_bicliques_cbo(G, [&](uint32_t R_mask, uint32_t C_mask) {
                ++local_bicliques;
                int s = 0, t = 0;
                array<uint32_t, 31> mat{};
                extract_submatrix(G, R_mask, C_mask, s, t, mat);
                CanonMat cm = canonicalize_matrix(s, t, mat.data());
                local_maximals.insert(cm);
            });

            size_t finished = done_classes.fetch_add(1) + 1;
            if (d == 5 && (finished % 500 == 0 || finished == basis_classes.size())) {
                lock_guard<mutex> lk(mtx);
                cout << "  Progress: " << finished << "/" << basis_classes.size()
                     << " classes done (thread local raw bicliques=" << local_bicliques << ")\n" << flush;
            }
        }
        total_raw_bicliques.fetch_add(local_bicliques);
        lock_guard<mutex> lk(mtx);
        for (const auto& m : local_maximals) global_maximals.insert(m);
    };

    vector<thread> threads;
    for (int i = 0; i < nthreads; ++i) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    vector<CanonMat> maximals(global_maximals.begin(), global_maximals.end());
    sort(maximals.begin(), maximals.end());

    auto t2 = chrono::steady_clock::now();
    double dt2 = chrono::duration<double>(t2 - t1).count();

    cout << "  Total raw maximal bicliques across all classes = " << total_raw_bicliques.load() << "\n";
    cout << "  Unique maximal basic real-rank-" << d << " classes = " << maximals.size() << "\n";
    cout << "  Elapsed: " << fixed << setprecision(3) << dt2 << " s\n";

    // Step 3: Verify EVERY maximal basic matrix independently (basicness, exact Bareiss rank == d, 2-sum property)
    cout << "[Step 3] Independently verifying basicness and exact Bareiss rank == " << d
         << " for all " << maximals.size() << " maximal classes...\n";

    map<pair<int, int>, size_t> dim_counts;
    map<pair<int, int>, size_t> dim_counts_no2sum;
    int k_max_square = 0;
    vector<CanonMat> maximal_no2sum;

    for (const auto& M : maximals) {
        // Note: CanonMat stores rows MSB-first (bit t-1-j is col j); basicness/rank/2-sum are col-order invariant!
        assert(is_basic_matrix(M.s, M.t, M.rows.data()));
        assert(exact_rank_bareiss(M.s, M.t, M.rows.data()) == d);
        dim_counts[{M.s, M.t}]++;
        k_max_square = max(k_max_square, static_cast<int>(min(M.s, M.t)));
        if (!has_2sum_property(M.s, M.t, M.rows.data())) {
            dim_counts_no2sum[{M.s, M.t}]++;
            maximal_no2sum.push_back(M);
        }
    }

    cout << "  ALL " << maximals.size() << " maximal matrices verified basic with exact Q-rank = " << d << "!\n";
    cout << "  EXACT k_max(" << d << ") = max min(s, t) = " << k_max_square << "\n";
    cout << "  Maximal basic dimension distribution (s x t with s <= t):\n";
    for (const auto& kv : dim_counts) {
        size_t n2 = dim_counts_no2sum.count(kv.first) ? dim_counts_no2sum[kv.first] : 0;
        cout << "    " << setw(2) << kv.first.first << " x " << setw(2) << kv.first.second
             << " : " << setw(6) << kv.second << " total  (" << n2 << " without 2-sum)\n";
    }
    cout << "  Total maximal basic matrices without 2-sum property: " << maximal_no2sum.size() << "\n";

    // Calibration checks for d=3 and d=4
    if (d == 3) {
        assert(basis_classes.size() == 7);
        assert(total_nonsing_ordered == 174);
        assert(k_max_square == 4);
        auto m44_no2 = extract_fixed_size_from_maximals(3, 4, 4, true, maximals);
        auto m44_no2_gb = enumerate_fixed_size_direct_GB(3, 4, 4, true, basis_classes);
        assert(m44_no2 == m44_no2_gb);
        cout << "  [Calibration d=3] 4x4 non-2-sum basic rank-3 classes: " << m44_no2.size()
             << " (direct G(B) agrees!)\n";
        for (size_t i = 0; i < m44_no2.size(); ++i) {
            cout << "    Rep #" << (i + 1) << ":\n";
            print_matrix_pretty(cout, m44_no2[i]);
        }
    } else if (d == 4) {
        assert(total_nonsing_ordered == 22560);
        assert(k_max_square == 7);
        auto m66_no2 = extract_fixed_size_from_maximals(4, 6, 6, true, maximals);
        auto m66_no2_gb = enumerate_fixed_size_direct_GB(4, 6, 6, true, basis_classes);
        assert(m66_no2 == m66_no2_gb);
        cout << "  [Calibration d=4] 6x6 non-2-sum basic rank-4 classes: " << m66_no2.size()
             << " (expected 4; direct G(B) agrees!)\n";
        assert(m66_no2.size() == 4);

        auto m77_no2 = extract_fixed_size_from_maximals(4, 7, 7, true, maximals);
        auto m77_no2_gb = enumerate_fixed_size_direct_GB(4, 7, 7, true, basis_classes);
        assert(m77_no2 == m77_no2_gb);
        cout << "  [Calibration d=4] 7x7 non-2-sum basic rank-4 classes: " << m77_no2.size()
             << " (direct G(B) agrees!)\n";

        auto m78_all = extract_fixed_size_from_maximals(4, 7, 8, false, maximals);
        auto m78_all_gb = enumerate_fixed_size_direct_GB(4, 7, 8, false, basis_classes);
        assert(m78_all == m78_all_gb);
        cout << "  [Calibration d=4] 7x8 basic rank-4 classes: " << m78_all.size()
             << " (expected 2; direct G(B) agrees!)\n";
        assert(m78_all.size() == 2);

        // Explicitly check the 4 matrices C6, A1, A2, A3 from realrank.tex!
        vector<array<uint32_t, 6>> paper_6x6 = {
            // C6
            {0b111000, 0b011100, 0b001110, 0b000111, 0b100011, 0b110001},
            // A1 (lines 1030-1035)
            {0b110010, 0b011011, 0b001101, 0b110101, 0b001010, 0b101110},
            // A2 (lines 1042-1047)
            {0b111001, 0b010101, 0b001001, 0b000110, 0b101010, 0b110110},
            // A3 (lines 1053-1058)
            {0b111000, 0b011100, 0b001110, 0b000111, 0b100011, 0b010101}
        };
        vector<CanonMat> paper_canon;
        for (const auto& pm : paper_6x6) {
            paper_canon.push_back(canonicalize_matrix(6, 6, pm.data()));
        }
        sort(paper_canon.begin(), paper_canon.end());
        assert(paper_canon == m66_no2);
        cout << "  [Calibration d=4] EXACT MATCH with Parnas-Shraibman {C6, A1, A2, A3}!\n";

        // Explicitly check the 2 matrices of size 8x7 from realrank.tex lines 1198-1219!
        vector<array<uint32_t, 8>> paper_8x7 = {
            {0b0111001, 0b1011010, 0b1101100, 0b1111000, 0b0011011, 0b0101101, 0b1001110, 0b0001111},
            {0b0111010, 0b1011100, 0b1101001, 0b1111101, 0b0110101, 0b1001000, 0b0010100, 0b0100001}
        };
        vector<CanonMat> paper_78_canon;
        for (const auto& pm : paper_8x7) {
            paper_78_canon.push_back(canonicalize_matrix(8, 7, pm.data()));
        }
        sort(paper_78_canon.begin(), paper_78_canon.end());
        assert(paper_78_canon == m78_all);
        cout << "  [Calibration d=4] EXACT MATCH with Parnas-Shraibman Lemma real478 (2 matrices of size 8x7)!\n";
    }

    if (!out_dir.empty()) {
        // Save basis classes summary and maximal catalog JSON
        string prefix = out_dir + "/rank" + to_string(d);
        {
            ofstream ofs(prefix + "_basis_classes.json");
            ofs << "{\n";
            ofs << "  \"d\": " << d << ",\n";
            ofs << "  \"total_ordered_nonsingular\": " << total_nonsing_ordered << ",\n";
            ofs << "  \"num_basis_classes\": " << basis_classes.size() << ",\n";
            ofs << "  \"det_distribution\": {";
            bool first = true;
            for (const auto& kv : det_hist) {
                if (!first) ofs << ", ";
                first = false;
                ofs << "\"" << kv.first << "\": " << kv.second;
            }
            ofs << "},\n";
            ofs << "  \"classes\": [\n";
            for (size_t i = 0; i < basis_classes.size(); ++i) {
                const auto& bc = basis_classes[i];
                ofs << "    {\"id\": " << i << ", \"det\": " << bc.det
                    << ", \"stab\": " << bc.stab_size
                    << ", \"orbit\": " << bc.orbit_ordered
                    << ", \"rows\": [";
                for (int r = 0; r < d; ++r) {
                    if (r) ofs << ",";
                    ofs << "\"";
                    for (int c = 0; c < d; ++c) ofs << (((bc.rows[r] >> c) & 1u) ? '1' : '0');
                    ofs << "\"";
                }
                ofs << "]}" << (i + 1 < basis_classes.size() ? "," : "") << "\n";
            }
            ofs << "  ]\n}\n";
        }
        {
            ofstream ofs(prefix + "_maximal_basic.json");
            ofs << "{\n";
            ofs << "  \"d\": " << d << ",\n";
            ofs << "  \"total_raw_bicliques\": " << total_raw_bicliques.load() << ",\n";
            ofs << "  \"num_maximal_classes\": " << maximals.size() << ",\n";
            ofs << "  \"k_max_square\": " << k_max_square << ",\n";
            ofs << "  \"dimension_counts\": {\n";
            size_t di = 0;
            for (const auto& kv : dim_counts) {
                ofs << "    \"" << kv.first.first << "x" << kv.first.second << "\": " << kv.second
                    << (++di < dim_counts.size() ? "," : "") << "\n";
            }
            ofs << "  },\n";
            ofs << "  \"matrices\": [\n";
            for (size_t i = 0; i < maximals.size(); ++i) {
                const auto& M = maximals[i];
                bool has2 = has_2sum_property(M.s, M.t, M.rows.data());
                ofs << "    {\"id\": " << i << ", \"s\": " << int(M.s) << ", \"t\": " << int(M.t)
                    << ", \"has_2sum\": " << (has2 ? "true" : "false")
                    << ", \"rows\": " << format_matrix_rows_json(M) << "}"
                    << (i + 1 < maximals.size() ? "," : "") << "\n";
            }
            ofs << "  ]\n}\n";
        }
        {
            ofstream ofs(prefix + "_maximal_no2sum.json");
            ofs << "{\n";
            ofs << "  \"d\": " << d << ",\n";
            ofs << "  \"description\": \"Maximal basic real-rank-" << d << " matrices that do not have the 2-sum property\",\n";
            ofs << "  \"count\": " << maximal_no2sum.size() << ",\n";
            ofs << "  \"matrices\": [\n";
            for (size_t i = 0; i < maximal_no2sum.size(); ++i) {
                const auto& M = maximal_no2sum[i];
                ofs << "    {\"id\": " << i << ", \"s\": " << int(M.s) << ", \"t\": " << int(M.t)
                    << ", \"rows\": " << format_matrix_rows_json(M) << "}"
                    << (i + 1 < maximal_no2sum.size() ? "," : "") << "\n";
            }
            ofs << "  ]\n}\n";
        }
    }
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "calibrate";
    string out_dir = (argc > 2) ? argv[2] : "";

    if (mode == "selftest") {
        run_selftest();
    } else if (mode == "calibrate") {
        run_selftest();
        run_rank(3, out_dir);
        run_rank(4, out_dir);
    } else if (mode == "rank5") {
        run_selftest();
        run_rank(5, out_dir);
    } else {
        cerr << "Usage: " << argv[0] << " [selftest|calibrate|rank5] [out_dir]\n";
        return 1;
    }
    return 0;
}
