// Clean-room independent exact enumerator of ALL maximal basic {0,1} matrices
// of real rank d in {3, 4, 5}.
//
// ZERO floating-point arithmetic anywhere (strictly exact int64_t / __int128).
// Independent formulation:
//   - Exhaustive C(2^d - 1, d) row-set enumeration of all nonsingular d x d {0,1} matrices
//   - Dual orbit verification: direct row-set tally vs Orbit-Stabilizer (2*(d!)^2 / |Stab|)
//   - Cross-checked against OEIS A055165 (d=3: 174, d=4: 22560, d=5: 12514320)
//   - Exact integer adjugate adj(B) with explicit identity assertion B * adj(B) == det(B) * I
//   - Exact Ganter/In-Close Galois-closed maximal biclique enumeration on G*(B)
//     (cross-checked by brute-force 2^{2^d - 1 - d} check for d=3,4)
//   - Exact individualization-refinement canonicalization with explicit permutation self-check
//   - Exact bitmask isolation-set solver i(M) + exact enumeration of all k-isolation-set induced submatrices
//
// Build: clang++ -O3 -std=c++20 -pthread -Wall -Wextra cleanroom_enum.cpp -o cleanroom_enum

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

static_assert(sizeof(int64_t) == 8, "Need 64-bit integer");

// ============================================================================
// Exact integer determinant via fraction-free Bareiss (works for any d <= 16)
// ============================================================================
int64_t exact_det_bareiss(std::vector<std::vector<int64_t>> A) {
    int n = (int)A.size();
    int64_t sign = 1;
    __int128 prev_piv = 1;
    std::vector<std::vector<__int128>> B(n, std::vector<__int128>(n));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            B[i][j] = A[i][j];

    for (int k = 0; k < n; ++k) {
        int pr = -1;
        for (int p = k; p < n; ++p) {
            if (B[p][k] != 0) { pr = p; break; }
        }
        if (pr == -1) return 0;
        if (pr != k) {
            std::swap(B[k], B[pr]);
            sign = -sign;
        }
        __int128 piv = B[k][k];
        for (int i = k + 1; i < n; ++i) {
            __int128 bik = B[i][k];
            for (int j = k + 1; j < n; ++j) {
                __int128 num = B[i][j] * piv - bik * B[k][j];
                if (num % prev_piv != 0) {
                    std::cerr << "FATAL: Bareiss divisibility violated!\n";
                    std::exit(2);
                }
                B[i][j] = num / prev_piv;
            }
            B[i][k] = 0;
        }
        prev_piv = piv;
    }
    __int128 res = (__int128)sign * B[n - 1][n - 1];
    return (int64_t)res;
}

int exact_rank_bareiss(const std::vector<uint32_t>& row_masks, int m) {
    int n = (int)row_masks.size();
    std::vector<std::vector<__int128>> A(n, std::vector<__int128>(m, 0));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < m; ++j)
            A[i][j] = (row_masks[i] >> j) & 1u;

    __int128 prev_piv = 1;
    int rank = 0;
    int lim = std::min(n, m);
    for (int k = 0; k < lim; ++k) {
        int pr = -1, pc = -1;
        for (int i = k; i < n && pr == -1; ++i)
            for (int j = k; j < m; ++j)
                if (A[i][j] != 0) { pr = i; pc = j; break; }
        if (pr == -1) break;
        if (pr != k) std::swap(A[k], A[pr]);
        if (pc != k) {
            for (int i = 0; i < n; ++i) std::swap(A[i][k], A[i][pc]);
        }
        __int128 piv = A[k][k];
        for (int i = k + 1; i < n; ++i) {
            __int128 aik = A[i][k];
            for (int j = k + 1; j < m; ++j) {
                __int128 num = A[i][j] * piv - aik * A[k][j];
                if (num % prev_piv != 0) {
                    std::cerr << "FATAL: Rectangular Bareiss divisibility violated!\n";
                    std::exit(2);
                }
                A[i][j] = num / prev_piv;
            }
            A[i][k] = 0;
        }
        prev_piv = piv;
        rank++;
    }
    return rank;
}

// Compute exact det(B) and adj(B) for a d x d {0,1} matrix given by row bitmasks.
// Asserts B * adj(B) == det(B) * I and adj(B) * B == det(B) * I.
void compute_exact_adjugate(
    int d,
    const std::vector<uint32_t>& B_rows,
    int64_t& out_det,
    std::vector<std::vector<int64_t>>& out_adj
) {
    std::vector<std::vector<int64_t>> B(d, std::vector<int64_t>(d));
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            B[i][j] = (B_rows[i] >> j) & 1u;

    out_det = exact_det_bareiss(B);
    if (out_det == 0) {
        std::cerr << "FATAL: singular matrix in compute_exact_adjugate\n";
        std::exit(2);
    }
    out_adj.assign(d, std::vector<int64_t>(d, 0));
    std::vector<std::vector<int64_t>> sub(d - 1, std::vector<int64_t>(d - 1));
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) {
            // adj(B)[i][j] = (-1)^(i+j) * det(B without row j, col i)
            int sr = 0;
            for (int r = 0; r < d; ++r) {
                if (r == j) continue;
                int sc = 0;
                for (int c = 0; c < d; ++c) {
                    if (c == i) continue;
                    sub[sr][sc++] = B[r][c];
                }
                sr++;
            }
            int64_t minor_det = exact_det_bareiss(sub);
            out_adj[i][j] = ((i + j) % 2 == 0) ? minor_det : -minor_det;
        }
    }
    // Assert B * adj(B) == det * I and adj(B) * B == det * I
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) {
            int64_t s1 = 0, s2 = 0;
            for (int k = 0; k < d; ++k) {
                s1 += B[i][k] * out_adj[k][j];
                s2 += out_adj[i][k] * B[k][j];
            }
            int64_t exp_val = (i == j) ? out_det : 0;
            if (s1 != exp_val || s2 != exp_val) {
                std::cerr << "FATAL: B * adj(B) != det * I!\n";
                std::exit(2);
            }
        }
    }
}

// ============================================================================
// Exact small-matrix representation & canonicalization (individualization-refinement)
// ============================================================================
struct BinMatrix {
    int n = 0;
    int m = 0;
    std::vector<uint32_t> rows; // row i bit j is M[i][j]

    bool operator<(const BinMatrix& o) const {
        if (n != o.n) return n < o.n;
        if (m != o.m) return m < o.m;
        return rows < o.rows;
    }
    bool operator==(const BinMatrix& o) const {
        return n == o.n && m == o.m && rows == o.rows;
    }
};

struct BinMatrixHash {
    size_t operator()(const BinMatrix& M) const {
        uint64_t h = (uint64_t)M.n * 1000003ULL + (uint64_t)M.m;
        for (uint32_t r : M.rows) {
            h ^= (uint64_t)r + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return (size_t)h;
    }
};

BinMatrix transpose_mat(const BinMatrix& M) {
    BinMatrix T;
    T.n = M.m;
    T.m = M.n;
    T.rows.assign(M.m, 0);
    for (int i = 0; i < M.n; ++i) {
        uint32_t r = M.rows[i];
        while (r) {
            int j = __builtin_ctz(r);
            T.rows[j] |= (1u << i);
            r &= r - 1;
        }
    }
    return T;
}

bool is_basic_mat(const BinMatrix& M) {
    if (M.n <= 0 || M.m <= 0) return false;
    std::unordered_set<uint32_t> seen_r;
    for (uint32_t r : M.rows) {
        if (r == 0) return false;
        if (!seen_r.insert(r).second) return false;
    }
    BinMatrix T = transpose_mat(M);
    std::unordered_set<uint32_t> seen_c;
    for (uint32_t c : T.rows) {
        if (c == 0) return false;
        if (!seen_c.insert(c).second) return false;
    }
    return true;
}

bool has_2sum_mat(const BinMatrix& M) {
    std::unordered_set<uint32_t> rset(M.rows.begin(), M.rows.end());
    for (int i = 0; i < M.n; ++i) {
        for (int j = i + 1; j < M.n; ++j) {
            if ((M.rows[i] & M.rows[j]) == 0) {
                uint32_t s = M.rows[i] | M.rows[j];
                if (rset.count(s)) return true;
            }
        }
    }
    BinMatrix T = transpose_mat(M);
    std::unordered_set<uint32_t> cset(T.rows.begin(), T.rows.end());
    for (int i = 0; i < T.n; ++i) {
        for (int j = i + 1; j < T.n; ++j) {
            if ((T.rows[i] & T.rows[j]) == 0) {
                uint32_t s = T.rows[i] | T.rows[j];
                if (cset.count(s)) return true;
            }
        }
    }
    return false;
}

using Cell = std::vector<int>;
using Part = std::vector<Cell>;

static void refine_partition(
    const std::vector<uint32_t>& row_masks,
    const std::vector<uint32_t>& col_masks,
    Part& r_cells,
    Part& c_cells
) {
    while (true) {
        bool changed = false;

        std::vector<uint32_t> c_masks(c_cells.size(), 0);
        for (size_t k = 0; k < c_cells.size(); ++k)
            for (int c : c_cells[k]) c_masks[k] |= (1u << c);

        Part new_r;
        new_r.reserve(row_masks.size());
        for (const auto& cell : r_cells) {
            if (cell.size() == 1) {
                new_r.push_back(cell);
                continue;
            }
            std::map<std::vector<uint8_t>, Cell> buckets;
            for (int r : cell) {
                std::vector<uint8_t> sig(c_masks.size());
                uint32_t rm = row_masks[r];
                for (size_t k = 0; k < c_masks.size(); ++k)
                    sig[k] = (uint8_t)__builtin_popcount(rm & c_masks[k]);
                buckets[std::move(sig)].push_back(r);
            }
            if (buckets.size() > 1) changed = true;
            for (auto& kv : buckets) new_r.push_back(std::move(kv.second));
        }
        r_cells = std::move(new_r);

        std::vector<uint32_t> r_masks(r_cells.size(), 0);
        for (size_t k = 0; k < r_cells.size(); ++k)
            for (int r : r_cells[k]) r_masks[k] |= (1u << r);

        Part new_c;
        new_c.reserve(col_masks.size());
        for (const auto& cell : c_cells) {
            if (cell.size() == 1) {
                new_c.push_back(cell);
                continue;
            }
            std::map<std::vector<uint8_t>, Cell> buckets;
            for (int c : cell) {
                std::vector<uint8_t> sig(r_masks.size());
                uint32_t cm = col_masks[c];
                for (size_t k = 0; k < r_masks.size(); ++k)
                    sig[k] = (uint8_t)__builtin_popcount(cm & r_masks[k]);
                buckets[std::move(sig)].push_back(c);
            }
            if (buckets.size() > 1) changed = true;
            for (auto& kv : buckets) new_c.push_back(std::move(kv.second));
        }
        c_cells = std::move(new_c);

        if (!changed) break;
    }
}

BinMatrix canon_oriented(const BinMatrix& M) {
    int n = M.n, m = M.m;
    const auto& row_masks = M.rows;
    BinMatrix T = transpose_mat(M);
    const auto& col_masks = T.rows;

    Part r_init(1), c_init(1);
    r_init[0].resize(n); std::iota(r_init[0].begin(), r_init[0].end(), 0);
    c_init[0].resize(m); std::iota(c_init[0].begin(), c_init[0].end(), 0);
    refine_partition(row_masks, col_masks, r_init, c_init);

    bool has_best = false;
    BinMatrix best;
    best.n = n; best.m = m;
    std::vector<int> best_rp, best_cp;
    std::vector<std::vector<int>> aut_r, aut_c;

    auto dfs = [&](auto&& self, const Part& r_cells, const Part& c_cells) -> void {
        int side = -1; // 0 = r, 1 = c
        int tidx = -1;
        size_t bsz = 1000000;
        for (int i = 0; i < (int)r_cells.size(); ++i) {
            if (r_cells[i].size() > 1 && r_cells[i].size() < bsz) {
                bsz = r_cells[i].size(); side = 0; tidx = i;
            }
        }
        for (int j = 0; j < (int)c_cells.size(); ++j) {
            if (c_cells[j].size() > 1 && c_cells[j].size() < bsz) {
                bsz = c_cells[j].size(); side = 1; tidx = j;
            }
        }
        if (side == -1) {
            std::vector<int> rp(n), cp(m);
            for (int i = 0; i < n; ++i) rp[i] = r_cells[i][0];
            for (int j = 0; j < m; ++j) cp[j] = c_cells[j][0];
            BinMatrix cand;
            cand.n = n; cand.m = m;
            cand.rows.assign(n, 0);
            for (int i = 0; i < n; ++i) {
                uint32_t rm = row_masks[rp[i]];
                uint32_t out = 0;
                for (int j = 0; j < m; ++j) {
                    if ((rm >> cp[j]) & 1u) out |= (1u << j);
                }
                cand.rows[i] = out;
            }
            if (!has_best || cand.rows < best.rows) {
                has_best = true;
                best = std::move(cand);
                best_rp = std::move(rp);
                best_cp = std::move(cp);
            } else if (cand.rows == best.rows) {
                std::vector<int> rmap(n), irm(n), cmap(m), icm(m);
                for (int i = 0; i < n; ++i) { rmap[best_rp[i]] = rp[i]; irm[rp[i]] = best_rp[i]; }
                for (int j = 0; j < m; ++j) { cmap[best_cp[j]] = cp[j]; icm[cp[j]] = best_cp[j]; }
                aut_r.push_back(std::move(rmap)); aut_c.push_back(std::move(cmap));
                aut_r.push_back(std::move(irm));  aut_c.push_back(std::move(icm));
            }
            return;
        }

        uint32_t fixed_r_mask = 0, fixed_c_mask = 0;
        for (const auto& cell : r_cells) if (cell.size() == 1) fixed_r_mask |= (1u << cell[0]);
        for (const auto& cell : c_cells) if (cell.size() == 1) fixed_c_mask |= (1u << cell[0]);

        const Cell& cell = (side == 0) ? r_cells[tidx] : c_cells[tidx];
        uint32_t cell_mask = 0;
        for (int v : cell) cell_mask |= (1u << v);
        uint32_t visited = 0;

        for (int x : cell) {
            if ((visited >> x) & 1u) continue;
            Cell rest;
            rest.reserve(cell.size() - 1);
            for (int v : cell) if (v != x) rest.push_back(v);

            Part nr = r_cells, nc = c_cells;
            if (side == 0) {
                nr.erase(nr.begin() + tidx);
                nr.insert(nr.begin() + tidx, std::move(rest));
                nr.insert(nr.begin() + tidx, Cell{x});
            } else {
                nc.erase(nc.begin() + tidx);
                nc.insert(nc.begin() + tidx, std::move(rest));
                nc.insert(nc.begin() + tidx, Cell{x});
            }
            refine_partition(row_masks, col_masks, nr, nc);
            self(self, nr, nc);

            visited |= (1u << x);
            if (!aut_r.empty()) {
                std::vector<int> frontier = {x};
                while (!frontier.empty()) {
                    int cur = frontier.back();
                    frontier.pop_back();
                    for (size_t a = 0; a < aut_r.size(); ++a) {
                        bool ok = true;
                        uint32_t fm = fixed_r_mask;
                        while (fm) {
                            int fr = __builtin_ctz(fm);
                            if (aut_r[a][fr] != fr) { ok = false; break; }
                            fm &= fm - 1;
                        }
                        if (!ok) continue;
                        fm = fixed_c_mask;
                        while (fm) {
                            int fc = __builtin_ctz(fm);
                            if (aut_c[a][fc] != fc) { ok = false; break; }
                            fm &= fm - 1;
                        }
                        if (!ok) continue;
                        int nxt = (side == 0) ? aut_r[a][cur] : aut_c[a][cur];
                        if (((cell_mask >> nxt) & 1u) && !((visited >> nxt) & 1u)) {
                            visited |= (1u << nxt);
                            frontier.push_back(nxt);
                        }
                    }
                }
            }
        }
    };

    dfs(dfs, r_init, c_init);
    // Explicit self-check of witness permutation!
    assert(has_best);
    for (int i = 0; i < n; ++i) {
        uint32_t out = 0;
        for (int j = 0; j < m; ++j)
            if ((M.rows[best_rp[i]] >> best_cp[j]) & 1u) out |= (1u << j);
        if (out != best.rows[i]) {
            std::cerr << "FATAL: Canonical witness verification failed!\n";
            std::exit(2);
        }
    }
    return best;
}

BinMatrix canon_matrix(const BinMatrix& M) {
    if (M.n < M.m) return canon_oriented(M);
    if (M.m < M.n) return canon_oriented(transpose_mat(M));
    BinMatrix c1 = canon_oriented(M);
    BinMatrix c2 = canon_oriented(transpose_mat(M));
    return (c1.rows <= c2.rows) ? c1 : c2;
}

// ============================================================================
// Exact isolation set i(M) via Tomita MaxClique + exact enumerator of size-k iso sets
// ============================================================================
int exact_isolation_size(const BinMatrix& M) {
    // Branch over the smaller dimension (exact row-by-row bitmask backtracking)
    BinMatrix work = (M.n <= M.m) ? M : transpose_mat(M);
    int n = work.n;
    // Order rows by popcount ascending
    std::vector<int> order(n);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](int a, int b) {
        return __builtin_popcount(work.rows[a]) < __builtin_popcount(work.rows[b]);
    });
    std::vector<uint32_t> rm(n);
    for (int i = 0; i < n; ++i) rm[i] = work.rows[order[i]];

    int best = 0;
    std::vector<std::pair<int, int>> chosen;
    chosen.reserve(n);

    auto dfs = [&](auto&& self, int pos, uint32_t used_cols) -> void {
        if ((int)chosen.size() > best) best = (int)chosen.size();
        if (pos == n || (int)chosen.size() + (n - pos) <= best) return;
        uint32_t avail = rm[pos] & ~used_cols;
        uint32_t row_cur = rm[pos];
        while (avail) {
            int c = __builtin_ctz(avail);
            avail &= avail - 1;
            bool ok = true;
            for (auto [pr, pc] : chosen) {
                if (((row_cur >> pc) & 1u) && ((rm[pr] >> c) & 1u)) {
                    ok = false; break;
                }
            }
            if (ok) {
                chosen.emplace_back(pos, c);
                self(self, pos + 1, used_cols | (1u << c));
                chosen.pop_back();
            }
        }
        if ((int)chosen.size() + (n - pos - 1) > best) {
            self(self, pos + 1, used_cols);
        }
    };
    dfs(dfs, 0, 0);
    return best;
}

// Enumerate all induced k x k submatrices from size-k isolation sets of M
void collect_iso_induced_submatrices(
    const BinMatrix& M,
    int target_k,
    std::unordered_set<BinMatrix, BinMatrixHash>& out_canons
) {
    int n = M.n, m = M.m;
    if (target_k > std::min(n, m)) return;
    std::vector<std::pair<int, int>> chosen;
    chosen.reserve(target_k);

    auto dfs = [&](auto&& self, int r, uint32_t used_cols) -> void {
        if ((int)chosen.size() == target_k) {
            BinMatrix sub;
            sub.n = target_k;
            sub.m = target_k;
            sub.rows.assign(target_k, 0);
            for (int i = 0; i < target_k; ++i) {
                int ri = chosen[i].first;
                uint32_t out = 0;
                for (int j = 0; j < target_k; ++j) {
                    int cj = chosen[j].second;
                    if ((M.rows[ri] >> cj) & 1u) out |= (1u << j);
                }
                sub.rows[i] = out;
            }
            out_canons.insert(canon_matrix(sub));
            return;
        }
        if (r == n || (int)chosen.size() + (n - r) < target_k) return;
        uint32_t avail = M.rows[r] & ~used_cols;
        while (avail) {
            int c = __builtin_ctz(avail);
            avail &= avail - 1;
            bool ok = true;
            for (auto [pr, pc] : chosen) {
                if (((M.rows[r] >> pc) & 1u) && ((M.rows[pr] >> c) & 1u)) {
                    ok = false; break;
                }
            }
            if (ok) {
                chosen.emplace_back(r, c);
                self(self, r + 1, used_cols | (1u << c));
                chosen.pop_back();
            }
        }
        if ((int)chosen.size() + (n - r - 1) >= target_k) {
            self(self, r + 1, used_cols);
        }
    };
    dfs(dfs, 0, 0);
}

// ============================================================================
// Step 1: Exhaustive enumeration of nonsingular d x d {0,1} bases up to
//         (S_d x S_d) rtimes Z_2 with dual orbit verification (OEIS A055165)
// ============================================================================
struct BaseClass {
    std::vector<uint32_t> rows; // d sorted row bitmasks
    int64_t orbit_ordered;
    int64_t stab_size;
};

static std::vector<uint32_t> permute_cols_and_sort(
    int d,
    const std::vector<uint32_t>& rows,
    const std::vector<int>& col_perm
) {
    std::vector<uint32_t> res(d, 0);
    for (int i = 0; i < d; ++i) {
        uint32_t r = rows[i];
        uint32_t out = 0;
        for (int j = 0; j < d; ++j) {
            if ((r >> col_perm[j]) & 1u) out |= (1u << j);
        }
        res[i] = out;
    }
    std::sort(res.begin(), res.end());
    return res;
}

static std::vector<uint32_t> transpose_d(int d, const std::vector<uint32_t>& rows) {
    std::vector<uint32_t> t(d, 0);
    for (int i = 0; i < d; ++i)
        for (int j = 0; j < d; ++j)
            if ((rows[i] >> j) & 1u) t[j] |= (1u << i);
    return t;
}

std::vector<BaseClass> enumerate_nonsingular_bases(int d, int64_t expected_a055165) {
    int V = (1 << d) - 1;
    std::vector<std::vector<int>> perms;
    {
        std::vector<int> p(d);
        std::iota(p.begin(), p.end(), 0);
        do { perms.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
    }
    int64_t dfact = (int64_t)perms.size();
    int64_t group_order = 2LL * dfact * dfact;

    auto canon_d = [&](const std::vector<uint32_t>& rows) {
        std::vector<uint32_t> best = permute_cols_and_sort(d, rows, perms[0]);
        for (size_t k = 1; k < perms.size(); ++k) {
            auto cand = permute_cols_and_sort(d, rows, perms[k]);
            if (cand < best) best = std::move(cand);
        }
        auto tr = transpose_d(d, rows);
        for (size_t k = 0; k < perms.size(); ++k) {
            auto cand = permute_cols_and_sort(d, tr, perms[k]);
            if (cand < best) best = std::move(cand);
        }
        return best;
    };

    auto stab_d = [&](const std::vector<uint32_t>& rows) {
        // rows is already sorted and all rows distinct -> unique row perm iff sorted row set matches
        int64_t st = 0;
        for (const auto& p : perms) {
            if (permute_cols_and_sort(d, rows, p) == rows) st++;
        }
        auto tr = transpose_d(d, rows);
        for (const auto& p : perms) {
            if (permute_cols_and_sort(d, tr, p) == rows) st++;
        }
        return st;
    };

    // Generate all C(V, d) subsets of {1..V}
    std::vector<std::vector<uint32_t>> subsets;
    {
        std::vector<uint32_t> cur;
        auto gen = [&](auto&& self, int start) -> void {
            if ((int)cur.size() == d) {
                subsets.push_back(cur);
                return;
            }
            for (int v = start; v <= V - (d - (int)cur.size()) + 1; ++v) {
                cur.push_back((uint32_t)v);
                self(self, v + 1);
                cur.pop_back();
            }
        };
        gen(gen, 1);
    }

    // Parallel scan over all C(V, d) subsets!
    unsigned nthreads = std::max(1u, std::min(16u, std::thread::hardware_concurrency()));
    std::vector<std::map<std::vector<uint32_t>, int64_t>> local_counts(nthreads);
    std::vector<int64_t> local_nonsing(nthreads, 0);

    std::vector<std::thread> threads;
    for (unsigned t = 0; t < nthreads; ++t) {
        threads.emplace_back([&, t]() {
            size_t begin = (subsets.size() * t) / nthreads;
            size_t end = (subsets.size() * (t + 1)) / nthreads;
            std::vector<std::vector<int64_t>> mat(d, std::vector<int64_t>(d));
            for (size_t idx = begin; idx < end; ++idx) {
                const auto& rows = subsets[idx];
                for (int i = 0; i < d; ++i)
                    for (int j = 0; j < d; ++j)
                        mat[i][j] = (rows[i] >> j) & 1u;
                if (exact_det_bareiss(mat) == 0) continue;
                local_nonsing[t]++;
                auto c = canon_d(rows);
                local_counts[t][c]++;
            }
        });
    }
    for (auto& th : threads) th.join();

    std::map<std::vector<uint32_t>, int64_t> total_rowsets;
    int64_t nonsing_rowsets = 0;
    for (unsigned t = 0; t < nthreads; ++t) {
        nonsing_rowsets += local_nonsing[t];
        for (const auto& kv : local_counts[t]) total_rowsets[kv.first] += kv.second;
    }

    int64_t total_ordered_direct = nonsing_rowsets * dfact;
    int64_t total_ordered_orbit_stab = 0;
    std::vector<BaseClass> classes;
    classes.reserve(total_rowsets.size());

    for (const auto& kv : total_rowsets) {
        int64_t st = stab_d(kv.first);
        if (group_order % st != 0) {
            std::cerr << "FATAL: group_order not divisible by stab!\n";
            std::exit(2);
        }
        int64_t orb = group_order / st;
        int64_t direct_orb = kv.second * dfact;
        if (orb != direct_orb) {
            std::cerr << "FATAL: Orbit mismatch! direct=" << direct_orb << " vs orbit-stab=" << orb << "\n";
            std::exit(2);
        }
        total_ordered_orbit_stab += orb;
        classes.push_back({kv.first, orb, st});
    }

    if (total_ordered_direct != total_ordered_orbit_stab) {
        std::cerr << "FATAL: Sum of orbits mismatch!\n";
        std::exit(2);
    }
    if (expected_a055165 > 0 && total_ordered_direct != expected_a055165) {
        std::cerr << "FATAL: OEIS A055165 mismatch! got " << total_ordered_direct
                  << " expected " << expected_a055165 << "\n";
        std::exit(2);
    }
    std::cout << "[d=" << d << "] Exhaustive C(" << V << "," << d << ")=" << subsets.size()
              << " -> nonsingular ordered matrices = " << total_ordered_direct
              << " (MATCHES OEIS A055165=" << expected_a055165 << "), "
              << "canonical classes = " << classes.size()
              << " (ALL orbit sizes verified against Orbit-Stabilizer!)\n";
    return classes;
}

// ============================================================================
// Step 2: For a canonical base B, build exact G(B) and enumerate ALL maximal
//         bicliques containing (R_B, C_B) via exact Ganter/In-Close algorithm
// ============================================================================
struct BaseEnumResult {
    std::vector<BinMatrix> maximal_matrices;
    uint64_t raw_biclique_count = 0;
};

BaseEnumResult enumerate_maximal_for_base(int d, const std::vector<uint32_t>& B_rows, bool bruteforce_verify) {
    int V = (1 << d) - 1;
    int64_t detB = 0;
    std::vector<std::vector<int64_t>> adjB;
    compute_exact_adjugate(d, B_rows, detB, adjB);

    // Identify basis rows and basis cols in {1..V}
    std::vector<uint32_t> B_cols = transpose_d(d, B_rows);
    std::unordered_set<uint32_t> basis_r_set(B_rows.begin(), B_rows.end());
    std::unordered_set<uint32_t> basis_c_set(B_cols.begin(), B_cols.end());
    assert((int)basis_r_set.size() == d && (int)basis_c_set.size() == d);

    std::vector<uint32_t> extra_rows, extra_cols;
    for (uint32_t v = 1; v <= (uint32_t)V; ++v) {
        if (!basis_r_set.count(v)) extra_rows.push_back(v);
        if (!basis_c_set.count(v)) extra_cols.push_back(v);
    }
    int M = (int)extra_rows.size(); // 2^d - 1 - d (4, 11, 26)
    assert(M == V - d && (int)extra_cols.size() == M);

    // Precompute exact integer bilinear form w(r, c) = r^T adj(B) c for all r, c in 1..V
    // First compute u[r][k] = sum_i r_i * adjB[i][k]
    std::vector<std::vector<int64_t>> u_vec(V + 1, std::vector<int64_t>(d, 0));
    for (uint32_t r = 1; r <= (uint32_t)V; ++r) {
        for (int i = 0; i < d; ++i) {
            if ((r >> i) & 1u) {
                for (int k = 0; k < d; ++k) u_vec[r][k] += adjB[i][k];
            }
        }
    }

    // Verify basis rows & basis cols compatibility with EVERY vector in 1..V
    for (int a = 0; a < d; ++a) {
        uint32_t rb = B_rows[a];
        for (uint32_t c = 1; c <= (uint32_t)V; ++c) {
            int64_t w = 0;
            for (int k = 0; k < d; ++k) if ((c >> k) & 1u) w += u_vec[rb][k];
            int64_t exp_w = ((c >> a) & 1u) ? detB : 0;
            if (w != exp_w) {
                std::cerr << "FATAL: basis row compatibility self-check failed!\n";
                std::exit(2);
            }
        }
    }
    for (int b = 0; b < d; ++b) {
        uint32_t cb = B_cols[b];
        for (uint32_t r = 1; r <= (uint32_t)V; ++r) {
            int64_t w = 0;
            for (int k = 0; k < d; ++k) if ((cb >> k) & 1u) w += u_vec[r][k];
            int64_t exp_w = ((r >> b) & 1u) ? detB : 0;
            if (w != exp_w) {
                std::cerr << "FATAL: basis col compatibility self-check failed!\n";
                std::exit(2);
            }
        }
    }

    // Build reduced bipartite graph G*(B) on extra_rows (0..M-1) x extra_cols (0..M-1)
    std::vector<uint32_t> adj_X(M, 0), adj_Y(M, 0);
    std::vector<uint32_t> val_X(M, 0); // bit y is 1 iff M[extra_rows[x], extra_cols[y]] == 1
    for (int x = 0; x < M; ++x) {
        uint32_t r = extra_rows[x];
        for (int y = 0; y < M; ++y) {
            uint32_t c = extra_cols[y];
            int64_t w = 0;
            for (int k = 0; k < d; ++k) if ((c >> k) & 1u) w += u_vec[r][k];
            if (w == 0 || w == detB) {
                adj_X[x] |= (1u << y);
                adj_Y[y] |= (1u << x);
                if (w == detB) val_X[x] |= (1u << y);
            }
        }
    }

    uint32_t ALL_X = (1u << M) - 1u;
    uint32_t ALL_Y = (1u << M) - 1u;

    auto psi = [&](uint32_t B_mask) -> uint32_t {
        uint32_t res = ALL_X;
        uint32_t tmp = B_mask;
        while (tmp) {
            int y = __builtin_ctz(tmp);
            res &= adj_Y[y];
            tmp &= tmp - 1;
        }
        return res;
    };

    auto phi = [&](uint32_t A_mask) -> uint32_t {
        uint32_t res = ALL_Y;
        uint32_t tmp = A_mask;
        while (tmp) {
            int x = __builtin_ctz(tmp);
            res &= adj_X[x];
            tmp &= tmp - 1;
        }
        return res;
    };

    std::vector<std::pair<uint32_t, uint32_t>> bicliques;

    // Exact Ganter / In-Close enumeration of ALL Galois-closed pairs (A, B) in G*(B)
    uint32_t A0 = psi(ALL_Y);
    assert(A0 == 0); // Proved mathematically: no extra row is compatible with ALL extra cols!

    auto enum_closed = [&](auto&& self, uint32_t A, uint32_t B_mask, int next_x) -> void {
        // Assert Galois closure invariant: A == psi(B_mask) and B_mask == phi(A)
        assert(psi(B_mask) == A);
        assert(phi(A) == B_mask);
        bicliques.emplace_back(A, B_mask);

        for (int x = next_x; x < M; ++x) {
            if ((A >> x) & 1u) continue;
            uint32_t B_new = B_mask & adj_X[x];
            uint32_t A_new = psi(B_new);
            uint32_t added = A_new & ~A;
            // Canonicality check: no vertex < x was newly added!
            uint32_t low_mask = (x == 0) ? 0u : ((1u << x) - 1u);
            if ((added & low_mask) != 0) continue;
            self(self, A_new, B_new, x + 1);
        }
    };
    enum_closed(enum_closed, A0, ALL_Y, 0);

    // Optional brute-force cross-check for d=3, 4 (M = 4, 11 -> 2^11 = 2048!)
    if (bruteforce_verify) {
        std::set<std::pair<uint32_t, uint32_t>> bf_set;
        for (uint32_t S = 0; S <= ALL_X; ++S) {
            uint32_t Bm = phi(S);
            uint32_t Am = psi(Bm);
            bf_set.emplace(Am, Bm);
        }
        std::set<std::pair<uint32_t, uint32_t>> gc_set(bicliques.begin(), bicliques.end());
        if (bf_set != gc_set || bicliques.size() != gc_set.size()) {
            std::cerr << "FATAL: Ganter/In-Close != brute-force maximal bicliques!\n";
            std::exit(2);
        }
    }

    // Materialize each maximal biclique as a BinMatrix and self-check basicness + exact rank == d
    BaseEnumResult out;
    out.raw_biclique_count = bicliques.size();
    out.maximal_matrices.reserve(bicliques.size());
    for (auto [A_mask, B_mask] : bicliques) {
        std::vector<int> xs, ys;
        for (int x = 0; x < M; ++x) if ((A_mask >> x) & 1u) xs.push_back(x);
        for (int y = 0; y < M; ++y) if ((B_mask >> y) & 1u) ys.push_back(y);
        int nr = d + (int)xs.size();
        int nc = d + (int)ys.size();
        BinMatrix mat;
        mat.n = nr;
        mat.m = nc;
        mat.rows.assign(nr, 0);

        // Top-left d x d: B
        for (int i = 0; i < d; ++i) {
            uint32_t r = B_rows[i]; // bits 0..d-1
            // Top-right d x |ys|: entry (i, d + idx) = bit i of extra_cols[ys[idx]]
            for (int j = 0; j < (int)ys.size(); ++j) {
                if ((extra_cols[ys[j]] >> i) & 1u) r |= (1u << (d + j));
            }
            mat.rows[i] = r;
        }
        // Bottom-left |xs| x d: extra_rows[xs[idx]]
        // Bottom-right |xs| x |ys|: val_X[xs[idx]] at bit ys[j]
        for (int i = 0; i < (int)xs.size(); ++i) {
            int x = xs[i];
            uint32_t r = extra_rows[x];
            uint32_t vx = val_X[x];
            for (int j = 0; j < (int)ys.size(); ++j) {
                if ((vx >> ys[j]) & 1u) r |= (1u << (d + j));
            }
            mat.rows[d + i] = r;
        }
        out.maximal_matrices.push_back(std::move(mat));
    }
    return out;
}

// ============================================================================
// JSON writer helper
// ============================================================================
void write_catalog_json(
    const std::string& path,
    int d,
    int64_t total_nonsingular_ordered,
    size_t num_base_classes,
    uint64_t total_raw_bicliques,
    const std::vector<BinMatrix>& unique_maximals,
    const std::vector<uint8_t>& has_2sum_vec,
    const std::vector<int>& iso_vec,
    const std::vector<BinMatrix>& unique_iso_induced,
    int iso_induced_k
) {
    std::ofstream out(path);
    if (!out) {
        std::cerr << "FATAL: Cannot open " << path << " for writing\n";
        std::exit(2);
    }
    int k_max = 0;
    int max_i = 0;
    std::map<std::pair<int, int>, int> shape_counts;
    int non2sum_count = 0;
    for (size_t idx = 0; idx < unique_maximals.size(); ++idx) {
        int s = unique_maximals[idx].n, t = unique_maximals[idx].m;
        k_max = std::max(k_max, std::min(s, t));
        max_i = std::max(max_i, iso_vec[idx]);
        shape_counts[{s, t}]++;
        if (!has_2sum_vec[idx]) non2sum_count++;
    }

    auto write_mat = [&](const BinMatrix& M) {
        out << "[";
        for (int i = 0; i < M.n; ++i) {
            if (i) out << ",";
            out << "[";
            for (int j = 0; j < M.m; ++j) {
                if (j) out << ",";
                out << ((M.rows[i] >> j) & 1u);
            }
            out << "]";
        }
        out << "]";
    };

    out << "{\n";
    out << "  \"d\": " << d << ",\n";
    out << "  \"nonsingular_dxd_ordered_count\": " << total_nonsingular_ordered << ",\n";
    out << "  \"nonsingular_dxd_classes\": " << num_base_classes << ",\n";
    out << "  \"total_raw_maximal_bicliques\": " << total_raw_bicliques << ",\n";
    out << "  \"unique_maximal_basic_classes\": " << unique_maximals.size() << ",\n";
    out << "  \"unique_maximal_non2sum_classes\": " << non2sum_count << ",\n";
    out << "  \"k_max_square\": " << k_max << ",\n";
    out << "  \"max_isolation_set\": " << max_i << ",\n";
    out << "  \"shape_counts\": {\n";
    bool first = true;
    for (const auto& kv : shape_counts) {
        if (!first) out << ",\n";
        first = false;
        out << "    \"" << kv.first.first << "x" << kv.first.second << "\": " << kv.second;
    }
    out << "\n  },\n";
    out << "  \"iso_induced_k\": " << iso_induced_k << ",\n";
    out << "  \"unique_iso_induced_kxk_classes\": " << unique_iso_induced.size() << ",\n";
    out << "  \"iso_induced_matrices\": [\n";
    for (size_t idx = 0; idx < unique_iso_induced.size(); ++idx) {
        if (idx) out << ",\n";
        out << "    ";
        write_mat(unique_iso_induced[idx]);
    }
    out << "\n  ],\n";
    out << "  \"maximal_matrices\": [\n";
    for (size_t idx = 0; idx < unique_maximals.size(); ++idx) {
        if (idx) out << ",\n";
        out << "    {\"id\": " << idx
            << ", \"rows\": " << unique_maximals[idx].n
            << ", \"cols\": " << unique_maximals[idx].m
            << ", \"has_2sum\": " << (has_2sum_vec[idx] ? "true" : "false")
            << ", \"i\": " << iso_vec[idx]
            << ", \"matrix\": ";
        write_mat(unique_maximals[idx]);
        out << "}";
    }
    out << "\n  ]\n";
    out << "}\n";
    out.close();
}

// ============================================================================
// Main driver for d in {3, 4, 5}
// ============================================================================
void run_dimension(int d, int64_t expected_a055165, const std::string& out_path) {
    bool bf_check = (d <= 4); // Full 2^11 brute-force biclique cross-check on d=3, 4!
    auto bases = enumerate_nonsingular_bases(d, expected_a055165);

    unsigned nthreads = std::max(1u, std::min(16u, std::thread::hardware_concurrency()));
    std::atomic<size_t> next_idx{0};
    std::vector<std::unordered_set<BinMatrix, BinMatrixHash>> local_canons(nthreads);
    std::vector<uint64_t> local_raw(nthreads, 0);

    std::vector<std::thread> threads;
    for (unsigned t = 0; t < nthreads; ++t) {
        threads.emplace_back([&, t]() {
            while (true) {
                size_t idx = next_idx.fetch_add(1);
                if (idx >= bases.size()) break;
                auto res = enumerate_maximal_for_base(d, bases[idx].rows, bf_check);
                local_raw[t] += res.raw_biclique_count;
                for (const auto& mat : res.maximal_matrices) {
                    local_canons[t].insert(canon_matrix(mat));
                }
            }
        });
    }
    for (auto& th : threads) th.join();

    uint64_t total_raw = 0;
    std::unordered_set<BinMatrix, BinMatrixHash> merged;
    for (unsigned t = 0; t < nthreads; ++t) {
        total_raw += local_raw[t];
        for (const auto& cm : local_canons[t]) merged.insert(cm);
    }

    std::vector<BinMatrix> unique_maximals(merged.begin(), merged.end());
    std::sort(unique_maximals.begin(), unique_maximals.end());

    // Verify EVERY unique maximal matrix: basicness, exact real rank == d, 2-sum, exact i(M)!
    std::vector<uint8_t> has_2sum_vec(unique_maximals.size(), 0);
    std::vector<int> iso_vec(unique_maximals.size(), 0);
    int iso_target = 2 * d - 2; // 4 for d=3, 6 for d=4, 8 for d=5
    std::vector<std::unordered_set<BinMatrix, BinMatrixHash>> local_iso_sub(nthreads);

    std::atomic<size_t> next_m{0};
    threads.clear();
    for (unsigned t = 0; t < nthreads; ++t) {
        threads.emplace_back([&, t]() {
            while (true) {
                size_t idx = next_m.fetch_add(1);
                if (idx >= unique_maximals.size()) break;
                const auto& M = unique_maximals[idx];
                if (!is_basic_mat(M)) {
                    std::cerr << "FATAL: Non-basic matrix in maximal catalog!\n";
                    std::exit(2);
                }
                int rk = exact_rank_bareiss(M.rows, M.m);
                if (rk != d) {
                    std::cerr << "FATAL: Real rank " << rk << " != " << d << " in maximal catalog!\n";
                    std::exit(2);
                }
                has_2sum_vec[idx] = has_2sum_mat(M);
                int iso_k = exact_isolation_size(M);
                iso_vec[idx] = iso_k;
                if (iso_k >= iso_target) {
                    collect_iso_induced_submatrices(M, iso_target, local_iso_sub[t]);
                }
            }
        });
    }
    for (auto& th : threads) th.join();

    std::unordered_set<BinMatrix, BinMatrixHash> merged_iso_sub;
    for (unsigned t = 0; t < nthreads; ++t)
        for (const auto& sm : local_iso_sub[t]) merged_iso_sub.insert(sm);
    std::vector<BinMatrix> unique_iso_sub(merged_iso_sub.begin(), merged_iso_sub.end());
    std::sort(unique_iso_sub.begin(), unique_iso_sub.end());

    // Print full summary
    int k_max = 0, max_i = 0, non2sum_cnt = 0;
    std::map<std::pair<int, int>, int> shape_counts;
    std::map<int, int> iso_hist;
    for (size_t idx = 0; idx < unique_maximals.size(); ++idx) {
        int s = unique_maximals[idx].n, t = unique_maximals[idx].m;
        k_max = std::max(k_max, std::min(s, t));
        max_i = std::max(max_i, iso_vec[idx]);
        shape_counts[{s, t}]++;
        iso_hist[iso_vec[idx]]++;
        if (!has_2sum_vec[idx]) non2sum_cnt++;
    }

    std::cout << "[d=" << d << "] total raw maximal bicliques = " << total_raw
              << ", unique maximal basic classes = " << unique_maximals.size()
              << " (non-2-sum maximal = " << non2sum_cnt << ")\n";
    std::cout << "[d=" << d << "] k_max(d) = " << k_max << ", max i(M) = " << max_i << "\n";
    std::cout << "[d=" << d << "] shapes (rows <= cols):";
    for (const auto& kv : shape_counts)
        std::cout << " " << kv.first.first << "x" << kv.first.second << ":" << kv.second;
    std::cout << "\n";
    std::cout << "[d=" << d << "] i(M) histogram:";
    for (const auto& kv : iso_hist)
        std::cout << " i=" << kv.first << ":" << kv.second;
    std::cout << "\n";
    std::cout << "[d=" << d << "] unique (" << iso_target << "x" << iso_target
              << ") submatrices induced by " << iso_target << "-isolation sets = "
              << unique_iso_sub.size() << "\n";

    write_catalog_json(
        out_path, d, expected_a055165, bases.size(), total_raw,
        unique_maximals, has_2sum_vec, iso_vec, unique_iso_sub, iso_target
    );
    std::cout << "[d=" << d << "] Wrote " << out_path << "\n\n";
}

int main(int argc, char** argv) {
    std::string out_dir = "./verify/results";
    int only_d = 0;
    if (argc >= 2) only_d = std::atoi(argv[1]);
    if (argc >= 3) out_dir = argv[2];

    if (only_d == 0 || only_d == 3)
        run_dimension(3, 174LL, out_dir + "/cleanroom_d3_maximal.json");
    if (only_d == 0 || only_d == 4)
        run_dimension(4, 22560LL, out_dir + "/cleanroom_d4_maximal.json");
    if (only_d == 0 || only_d == 5)
        run_dimension(5, 12514320LL, out_dir + "/cleanroom_d5_maximal.json");
    return 0;
}
