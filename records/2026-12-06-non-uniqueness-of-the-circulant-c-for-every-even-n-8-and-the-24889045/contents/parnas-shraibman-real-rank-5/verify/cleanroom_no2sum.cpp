// Clean-room independent re-enumeration of ALL 2-sum-free basic real-rank-5 matrices
// of size s x t with min(s, t) >= 8, starting strictly from verify/results/cleanroom_d5_maximal.json.
// Compares directly against rank5/results/rank5_{8x8,9x9,10x10,11x11}_no2sum.json
// and rank5_maximal_2sum_free_min8.json (exact canonical bijection!).
//
// Build: clang++ -O3 -std=c++20 -pthread -Wall -Wextra cleanroom_no2sum.cpp -o cleanroom_no2sum

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct BinMatrix {
    int n = 0;
    int m = 0;
    std::vector<uint32_t> rows;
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
        for (uint32_t r : M.rows)
            h ^= (uint64_t)r + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return (size_t)h;
    }
};

BinMatrix transpose_mat(const BinMatrix& M) {
    BinMatrix T{M.m, M.n, std::vector<uint32_t>(M.m, 0)};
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
        if (pc != k) for (int i = 0; i < n; ++i) std::swap(A[i][k], A[i][pc]);
        __int128 piv = A[k][k];
        for (int i = k + 1; i < n; ++i) {
            __int128 aik = A[i][k];
            for (int j = k + 1; j < m; ++j) {
                __int128 num = A[i][j] * piv - aik * A[k][j];
                assert(num % prev_piv == 0);
                A[i][j] = num / prev_piv;
            }
            A[i][k] = 0;
        }
        prev_piv = piv;
        rank++;
    }
    return rank;
}

bool is_basic_and_no2sum(const BinMatrix& M) {
    // Check rows: nonzero, distinct, no 2-sum
    for (int i = 0; i < M.n; ++i) {
        if (M.rows[i] == 0) return false;
        for (int j = i + 1; j < M.n; ++j)
            if (M.rows[i] == M.rows[j]) return false;
    }
    for (int i = 0; i < M.n; ++i) {
        for (int j = i + 1; j < M.n; ++j) {
            if ((M.rows[i] & M.rows[j]) == 0) {
                uint32_t s = M.rows[i] | M.rows[j];
                for (int k = 0; k < M.n; ++k) if (M.rows[k] == s) return false;
            }
        }
    }
    // Check cols
    BinMatrix T = transpose_mat(M);
    for (int i = 0; i < T.n; ++i) {
        if (T.rows[i] == 0) return false;
        for (int j = i + 1; j < T.n; ++j)
            if (T.rows[i] == T.rows[j]) return false;
    }
    for (int i = 0; i < T.n; ++i) {
        for (int j = i + 1; j < T.n; ++j) {
            if ((T.rows[i] & T.rows[j]) == 0) {
                uint32_t s = T.rows[i] | T.rows[j];
                for (int k = 0; k < T.n; ++k) if (T.rows[k] == s) return false;
            }
        }
    }
    return true;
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
        for (const auto& cell : r_cells) {
            if (cell.size() == 1) { new_r.push_back(cell); continue; }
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
        for (const auto& cell : c_cells) {
            if (cell.size() == 1) { new_c.push_back(cell); continue; }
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
    BinMatrix best{n, m, {}};
    std::vector<int> best_rp, best_cp;
    std::vector<std::vector<int>> aut_r, aut_c;

    auto dfs = [&](auto&& self, const Part& r_cells, const Part& c_cells) -> void {
        int side = -1, tidx = -1;
        size_t bsz = 1000000;
        for (int i = 0; i < (int)r_cells.size(); ++i)
            if (r_cells[i].size() > 1 && r_cells[i].size() < bsz) { bsz = r_cells[i].size(); side = 0; tidx = i; }
        for (int j = 0; j < (int)c_cells.size(); ++j)
            if (c_cells[j].size() > 1 && c_cells[j].size() < bsz) { bsz = c_cells[j].size(); side = 1; tidx = j; }
        if (side == -1) {
            std::vector<int> rp(n), cp(m);
            for (int i = 0; i < n; ++i) rp[i] = r_cells[i][0];
            for (int j = 0; j < m; ++j) cp[j] = c_cells[j][0];
            BinMatrix cand{n, m, std::vector<uint32_t>(n, 0)};
            for (int i = 0; i < n; ++i) {
                uint32_t rm = row_masks[rp[i]], out = 0;
                for (int j = 0; j < m; ++j) if ((rm >> cp[j]) & 1u) out |= (1u << j);
                cand.rows[i] = out;
            }
            if (!has_best || cand.rows < best.rows) {
                has_best = true; best = std::move(cand); best_rp = std::move(rp); best_cp = std::move(cp);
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
                    int cur = frontier.back(); frontier.pop_back();
                    for (size_t a = 0; a < aut_r.size(); ++a) {
                        bool ok = true;
                        uint32_t fm = fixed_r_mask;
                        while (fm) { int fr = __builtin_ctz(fm); if (aut_r[a][fr] != fr) { ok = false; break; } fm &= fm - 1; }
                        if (!ok) continue;
                        fm = fixed_c_mask;
                        while (fm) { int fc = __builtin_ctz(fm); if (aut_c[a][fc] != fc) { ok = false; break; } fm &= fm - 1; }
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
    return best;
}

BinMatrix canon_matrix(const BinMatrix& M) {
    if (M.n < M.m) return canon_oriented(M);
    if (M.m < M.n) return canon_oriented(transpose_mat(M));
    BinMatrix c1 = canon_oriented(M);
    BinMatrix c2 = canon_oriented(transpose_mat(M));
    return (c1.rows <= c2.rows) ? c1 : c2;
}

// Minimal parser for our cleanroom_d5_maximal.json (reads "matrix": [[...]])
std::vector<BinMatrix> load_cleanroom_maximals(const std::string& path) {
    std::ifstream in(path);
    std::string content((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    std::vector<BinMatrix> mats;
    size_t pos = content.find("\"maximal_matrices\"");
    assert(pos != std::string::npos);
    while (true) {
        size_t mpos = content.find("\"matrix\": [", pos);
        if (mpos == std::string::npos) break;
        pos = mpos + 11;
        std::vector<uint32_t> rows;
        int m_cols = -1;
        while (pos < content.size()) {
            while (pos < content.size() && (content[pos] == ' ' || content[pos] == ',' || content[pos] == '\n')) pos++;
            if (content[pos] == ']') { pos++; break; }
            assert(content[pos] == '[');
            pos++;
            uint32_t rmask = 0;
            int col = 0;
            while (content[pos] != ']') {
                if (content[pos] == '0' || content[pos] == '1') {
                    if (content[pos] == '1') rmask |= (1u << col);
                    col++;
                }
                pos++;
            }
            pos++; // skip ']'
            if (m_cols == -1) m_cols = col;
            assert(col == m_cols);
            rows.push_back(rmask);
        }
        mats.push_back({(int)rows.size(), m_cols, std::move(rows)});
    }
    return mats;
}

// Parse rank5/results/rank5_*.json ("rows": ["0101...", ...])
std::vector<BinMatrix> load_rank5_rowstrings(const std::string& path) {
    std::ifstream in(path);
    std::string content((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    std::vector<BinMatrix> mats;
    size_t pos = 0;
    while (true) {
        size_t rpos = content.find("\"rows\": [", pos);
        if (rpos == std::string::npos) break;
        pos = rpos + 9;
        std::vector<uint32_t> rows;
        int m_cols = -1;
        while (pos < content.size()) {
            while (pos < content.size() && content[pos] != '"' && content[pos] != ']') pos++;
            if (content[pos] == ']') { pos++; break; }
            pos++; // skip '"'
            uint32_t rmask = 0;
            int col = 0;
            while (content[pos] != '"') {
                if (content[pos] == '1') rmask |= (1u << col);
                col++;
                pos++;
            }
            pos++; // skip '"'
            if (m_cols == -1) m_cols = col;
            rows.push_back(rmask);
        }
        mats.push_back({(int)rows.size(), m_cols, std::move(rows)});
    }
    return mats;
}

int main() {
    std::string cr_path = "./verify/results/cleanroom_d5_maximal.json";
    std::string r5_dir = "./rank5/results/";
    auto maximals = load_cleanroom_maximals(cr_path);
    assert(maximals.size() == 213);

    // Filter to those with min(n, m) >= 8 (since n <= m in cleanroom_d5_maximal.json, n >= 8)
    std::vector<BinMatrix> cands;
    for (const auto& M : maximals) if (M.n >= 8 && M.m >= 8) cands.push_back(M);
    std::cout << "Loaded " << maximals.size() << " cleanroom maximals (" << cands.size() << " with min(s,t)>=8)\n";

    unsigned nthreads = std::max(1u, std::min(16u, std::thread::hardware_concurrency()));
    std::atomic<size_t> next_idx{0};
    std::vector<std::unordered_set<BinMatrix, BinMatrixHash>> local_all(nthreads);

    std::vector<std::thread> threads;
    for (unsigned t = 0; t < nthreads; ++t) {
        threads.emplace_back([&, t]() {
            while (true) {
                size_t idx = next_idx.fetch_add(1);
                if (idx >= cands.size()) break;
                const auto& M = cands[idx];
                int n = M.n, m = M.m;

                // Precompute row 2-sum triples of M (any 2-sum-free submatrix cannot contain all 3!)
                std::vector<uint32_t> row_forbid_triples;
                for (int i = 0; i < n; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        if ((M.rows[i] & M.rows[j]) == 0) {
                            uint32_t s = M.rows[i] | M.rows[j];
                            for (int k = 0; k < n; ++k) {
                                if (M.rows[k] == s) {
                                    row_forbid_triples.push_back((1u << i) | (1u << j) | (1u << k));
                                }
                            }
                        }
                    }
                }

                // Iterate all row subsets R with |R| >= 8 avoiding row_forbid_triples
                for (uint32_t rmask = 0; rmask < (1u << n); ++rmask) {
                    int rn = __builtin_popcount(rmask);
                    if (rn < 8) continue;
                    bool bad_r = false;
                    for (uint32_t tri : row_forbid_triples) {
                        if ((rmask & tri) == tri) { bad_r = true; break; }
                    }
                    if (bad_r) continue;

                    std::vector<int> rlist;
                    for (int i = 0; i < n; ++i) if ((rmask >> i) & 1u) rlist.push_back(i);

                    // Extract column vectors restricted to R
                    std::vector<uint32_t> col_vecs(m, 0);
                    for (int j = 0; j < m; ++j) {
                        uint32_t cv = 0;
                        for (int ri = 0; ri < rn; ++ri)
                            if ((M.rows[rlist[ri]] >> j) & 1u) cv |= (1u << ri);
                        col_vecs[j] = cv;
                    }

                    // Keep only nonzero columns; record duplicate pairs and 2-sum triples among columns on R!
                    std::vector<int> valid_cols;
                    for (int j = 0; j < m; ++j) if (col_vecs[j] != 0) valid_cols.push_back(j);
                    int vc = (int)valid_cols.size();
                    if (vc < 8) continue;

                    std::vector<uint32_t> col_dup_mask(vc, 0);
                    for (int a = 0; a < vc; ++a)
                        for (int b = a + 1; b < vc; ++b)
                            if (col_vecs[valid_cols[a]] == col_vecs[valid_cols[b]]) {
                                col_dup_mask[a] |= (1u << b);
                                col_dup_mask[b] |= (1u << a);
                            }

                    // Column 2-sum triples indexed by max element in 0..vc-1
                    std::vector<std::vector<uint32_t>> col_triples_at(vc);
                    for (int a = 0; a < vc; ++a) {
                        uint32_t va = col_vecs[valid_cols[a]];
                        for (int b = a + 1; b < vc; ++b) {
                            uint32_t vb = col_vecs[valid_cols[b]];
                            if ((va & vb) == 0) {
                                uint32_t s = va | vb;
                                for (int c = 0; c < vc; ++c) {
                                    if (c != a && c != b && col_vecs[valid_cols[c]] == s) {
                                        int mx = std::max({a, b, c});
                                        uint32_t other2 = ((1u << a) | (1u << b) | (1u << c)) & ~(1u << mx);
                                        col_triples_at[mx].push_back(other2);
                                    }
                                }
                            }
                        }
                    }

                    // Branch over valid_cols to build subsets C of size >= 8 avoiding dup pairs & 2-sum triples
                    auto col_dfs = [&](auto&& self, int pos, uint32_t chosen, int cnt) -> void {
                        if (cnt + (vc - pos) < 8) return;
                        if (pos == vc) {
                            // Build submatrix (rn x cnt)
                            BinMatrix sub{rn, cnt, std::vector<uint32_t>(rn, 0)};
                            int ci = 0;
                            for (int b = 0; b < vc; ++b) {
                                if ((chosen >> b) & 1u) {
                                    uint32_t cv = col_vecs[valid_cols[b]];
                                    for (int ri = 0; ri < rn; ++ri)
                                        if ((cv >> ri) & 1u) sub.rows[ri] |= (1u << ci);
                                    ci++;
                                }
                            }
                            if (!is_basic_and_no2sum(sub)) return;
                            if (exact_rank_bareiss(sub.rows, sub.m) != 5) return;
                            local_all[t].insert(canon_matrix(sub));
                            return;
                        }
                        // Option 1: include pos (if no dup with chosen and no triple completed)
                        if ((chosen & col_dup_mask[pos]) == 0) {
                            bool ok = true;
                            for (uint32_t o2 : col_triples_at[pos]) {
                                if ((chosen & o2) == o2) { ok = false; break; }
                            }
                            if (ok) self(self, pos + 1, chosen | (1u << pos), cnt + 1);
                        }
                        // Option 2: exclude pos
                        self(self, pos + 1, chosen, cnt);
                    };
                    col_dfs(col_dfs, 0, 0, 0);
                }
            }
        });
    }
    for (auto& th : threads) th.join();

    std::unordered_set<BinMatrix, BinMatrixHash> all_no2sum;
    for (unsigned t = 0; t < nthreads; ++t)
        for (const auto& M : local_all[t]) all_no2sum.insert(M);

    std::map<std::pair<int, int>, int> shape_hist;
    std::unordered_set<BinMatrix, BinMatrixHash> sq8, sq9, sq10, sq11;
    for (const auto& M : all_no2sum) {
        shape_hist[{M.n, M.m}]++;
        if (M.n == 8 && M.m == 8) sq8.insert(M);
        if (M.n == 9 && M.m == 9) sq9.insert(M);
        if (M.n == 10 && M.m == 10) sq10.insert(M);
        if (M.n == 11 && M.m == 11) sq11.insert(M);
    }

    std::cout << "Cleanroom ALL 2-sum-free basic rank-5 (min>=8) total classes: " << all_no2sum.size() << "\n";
    std::cout << "  8x8=" << sq8.size() << ", 9x9=" << sq9.size()
              << ", 10x10=" << sq10.size() << ", 11x11=" << sq11.size() << "\n";

    // Compute EXACT inclusion-maximal 2-sum-free matrices (min>=8):
    // Mark EVERY proper submatrix (size >= 8x8) of EVERY M in all_no2sum as non-maximal!
    std::vector<BinMatrix> all_vec(all_no2sum.begin(), all_no2sum.end());
    std::vector<std::unordered_set<BinMatrix, BinMatrixHash>> local_nonmax(nthreads);
    std::atomic<size_t> next_nm{0};
    threads.clear();
    for (unsigned t = 0; t < nthreads; ++t) {
        threads.emplace_back([&, t]() {
            while (true) {
                size_t idx = next_nm.fetch_add(1);
                if (idx >= all_vec.size()) break;
                const auto& M = all_vec[idx];
                int n = M.n, m = M.m;
                if (n == 8 && m == 8) continue;
                for (uint32_t rm = 0; rm < (1u << n); ++rm) {
                    int rn = __builtin_popcount(rm);
                    if (rn < 8) continue;
                    std::vector<int> rl;
                    for (int i = 0; i < n; ++i) if ((rm >> i) & 1u) rl.push_back(i);
                    for (uint32_t cm = 0; cm < (1u << m); ++cm) {
                        int cn = __builtin_popcount(cm);
                        if (cn < 8) continue;
                        if (rn == n && cn == m) continue; // proper submatrix only
                        BinMatrix sub{rn, cn, std::vector<uint32_t>(rn, 0)};
                        std::vector<int> cl;
                        for (int j = 0; j < m; ++j) if ((cm >> j) & 1u) cl.push_back(j);
                        for (int i = 0; i < rn; ++i) {
                            uint32_t out = 0;
                            for (int j = 0; j < cn; ++j)
                                if ((M.rows[rl[i]] >> cl[j]) & 1u) out |= (1u << j);
                            sub.rows[i] = out;
                        }
                        if (!is_basic_and_no2sum(sub)) continue;
                        local_nonmax[t].insert(canon_matrix(sub));
                    }
                }
            }
        });
    }
    for (auto& th : threads) th.join();

    std::unordered_set<BinMatrix, BinMatrixHash> nonmax;
    for (unsigned t = 0; t < nthreads; ++t)
        for (const auto& M : local_nonmax[t]) nonmax.insert(M);

    std::unordered_set<BinMatrix, BinMatrixHash> max_no2sum;
    std::map<std::pair<int, int>, int> max_shapes;
    for (const auto& M : all_no2sum) {
        if (!nonmax.count(M)) {
            max_no2sum.insert(M);
            max_shapes[{M.n, M.m}]++;
        }
    }
    std::cout << "Cleanroom inclusion-maximal 2-sum-free (min>=8): " << max_no2sum.size() << "\n  shapes:";
    for (const auto& kv : max_shapes) std::cout << " " << kv.first.first << "x" << kv.first.second << ":" << kv.second;
    std::cout << "\n";

    // Cross-compare exact canonical sets against rank5-classifier's files!
    auto check_file = [&](const std::string& fname, const std::unordered_set<BinMatrix, BinMatrixHash>& expected) {
        auto loaded = load_rank5_rowstrings(r5_dir + fname);
        std::unordered_set<BinMatrix, BinMatrixHash> got;
        for (const auto& M : loaded) got.insert(canon_matrix(M));
        if (got.size() != loaded.size()) {
            std::cerr << "FAIL: duplicates in " << fname << "\n";
            std::exit(2);
        }
        if (got != expected) {
            int only_got = 0, only_exp = 0;
            for (const auto& M : got) if (!expected.count(M)) only_got++;
            for (const auto& M : expected) if (!got.count(M)) only_exp++;
            std::cerr << "FAIL: " << fname << " mismatch! rank5=" << got.size()
                      << " cleanroom=" << expected.size()
                      << " only_rank5=" << only_got << " only_cleanroom=" << only_exp << "\n";
            std::exit(2);
        }
        std::cout << "[PASS] " << fname << ": EXACT set equality across all " << expected.size() << " canonical classes!\n";
    };

    check_file("rank5_8x8_no2sum.json", sq8);
    check_file("rank5_9x9_no2sum.json", sq9);
    check_file("rank5_10x10_no2sum.json", sq10);
    check_file("rank5_11x11_no2sum.json", sq11);
    check_file("rank5_maximal_2sum_free_min8.json", max_no2sum);
    return 0;
}
