// Exact maximum isolation set (1-fooling set) solver via bitset BBMC (Tomita).
// Zero floating-point arithmetic. Exact verification on every output.
// Compile shared lib: clang++ -O3 -std=c++20 -march=native -shared -fPIC iso_clique.cpp -o libiso_clique.dylib
// Compile CLI:        clang++ -O3 -std=c++20 -march=native -DISO_CLI iso_clique.cpp -o iso_clique

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

namespace {

constexpr int MAX_WORDS = 32; // Supports up to 2048 1-entries (covers up to 45x45 dense)
constexpr int MAX_V = MAX_WORDS * 64;

struct Bits {
    uint64_t w[MAX_WORDS];

    inline void clear(int nw) {
        for (int i = 0; i < nw; ++i) w[i] = 0;
    }
    inline void set(int bit) { w[bit >> 6] |= (uint64_t(1) << (bit & 63)); }
    inline void reset(int bit) { w[bit >> 6] &= ~(uint64_t(1) << (bit & 63)); }
    inline bool test(int bit) const { return (w[bit >> 6] >> (bit & 63)) & 1ULL; }
    inline bool empty(int nw) const {
        uint64_t acc = 0;
        for (int i = 0; i < nw; ++i) acc |= w[i];
        return acc == 0;
    }
    inline int first_bit(int nw) const {
        for (int i = 0; i < nw; ++i) {
            if (w[i]) return (i << 6) + std::countr_zero(w[i]);
        }
        return -1;
    }
};

struct IsoSolver {
    int n_rows = 0;
    int n_cols = 0;
    int V = 0;
    int nw = 0;
    std::vector<uint8_t> mat;
    std::vector<int> erow;
    std::vector<int> ecol;
    std::vector<Bits> adj;
    std::vector<int> best;
    std::vector<int> cur;
    uint64_t nodes = 0;

    // Temporary scratch per recursion depth (max depth <= min(n_rows, n_cols) <= 64)
    static constexpr int MAX_DEPTH = 128;
    std::array<std::vector<int>, MAX_DEPTH> order_buf;
    std::array<std::vector<int>, MAX_DEPTH> color_buf;

    void init(int rows, int cols, const uint8_t* data) {
        n_rows = rows;
        n_cols = cols;
        mat.assign(data, data + rows * cols);

        std::vector<int> raw_r, raw_c;
        raw_r.reserve(rows * cols);
        raw_c.reserve(rows * cols);
        for (int r = 0; r < rows; ++r) {
            for (int c = 0; c < cols; ++c) {
                uint8_t val = data[r * cols + c];
                assert(val == 0 || val == 1);
                if (val == 1) {
                    raw_r.push_back(r);
                    raw_c.push_back(c);
                }
            }
        }
        V = static_cast<int>(raw_r.size());
        assert(V <= MAX_V);
        nw = (V + 63) >> 6;

        // Compute degrees in conflict-complement graph to order vertices (descending degree)
        std::vector<int> deg(V, 0);
        for (int i = 0; i < V; ++i) {
            int ri = raw_r[i], ci = raw_c[i];
            for (int j = i + 1; j < V; ++j) {
                int rj = raw_r[j], cj = raw_c[j];
                if (ri != rj && ci != cj) {
                    if (mat[ri * cols + cj] == 0 || mat[rj * cols + ci] == 0) {
                        deg[i]++;
                        deg[j]++;
                    }
                }
            }
        }

        // Degeneracy / descending degree ordering (Tomita MCQ uses descending degree)
        std::vector<int> perm(V);
        for (int i = 0; i < V; ++i) perm[i] = i;
        std::sort(perm.begin(), perm.end(), [&](int a, int b) {
            if (deg[a] != deg[b]) return deg[a] > deg[b];
            if (raw_r[a] != raw_r[b]) return raw_r[a] < raw_r[b];
            return raw_c[a] < raw_c[b];
        });

        erow.resize(V);
        ecol.resize(V);
        for (int i = 0; i < V; ++i) {
            erow[i] = raw_r[perm[i]];
            ecol[i] = raw_c[perm[i]];
        }

        adj.resize(V);
        for (int i = 0; i < V; ++i) adj[i].clear(nw);
        for (int i = 0; i < V; ++i) {
            int ri = erow[i], ci = ecol[i];
            for (int j = i + 1; j < V; ++j) {
                int rj = erow[j], cj = ecol[j];
                if (ri != rj && ci != cj) {
                    if (mat[ri * cols + cj] == 0 || mat[rj * cols + ci] == 0) {
                        adj[i].set(j);
                        adj[j].set(i);
                    }
                }
            }
        }

        best.clear();
        cur.clear();
        nodes = 0;
        for (int d = 0; d < MAX_DEPTH; ++d) {
            order_buf[d].reserve(V);
            color_buf[d].reserve(V);
        }
    }

    void expand(Bits P, int depth) {
        nodes++;
        auto& ord = order_buf[depth];
        auto& col = color_buf[depth];
        ord.clear();
        col.clear();

        // Greedy sequential coloring of P in bitset form
        Bits avail = P;
        int color = 0;
        while (!avail.empty(nw)) {
            color++;
            Bits cand = avail;
            while (true) {
                int v = cand.first_bit(nw);
                if (v < 0) break;
                ord.push_back(v);
                col.push_back(color);
                avail.reset(v);
                cand.reset(v);
                // Remove all neighbors of v from cand (independent set = color class)
                const Bits& av = adj[v];
                for (int w = 0; w < nw; ++w) cand.w[w] &= ~av.w[w];
            }
        }

        const int cur_sz = static_cast<int>(cur.size());
        const int m = static_cast<int>(ord.size());
        for (int i = m - 1; i >= 0; --i) {
            if (cur_sz + col[i] <= static_cast<int>(best.size())) {
                return;
            }
            int v = ord[i];
            P.reset(v);

            cur.push_back(v);
            if (static_cast<int>(cur.size()) > static_cast<int>(best.size())) {
                best = cur;
            }

            Bits P_next;
            uint64_t any = 0;
            const Bits& av = adj[v];
            for (int w = 0; w < nw; ++w) {
                uint64_t val = P.w[w] & av.w[w];
                P_next.w[w] = val;
                any |= val;
            }
            if (any) {
                // Additional tight row/col bound when n_rows, n_cols <= 64
                if (n_rows <= 64 && n_cols <= 64) {
                    uint64_t rmask = 0, cmask = 0;
                    for (int w = 0; w < nw; ++w) {
                        uint64_t x = P_next.w[w];
                        while (x) {
                            int b = (w << 6) + std::countr_zero(x);
                            rmask |= (uint64_t(1) << erow[b]);
                            cmask |= (uint64_t(1) << ecol[b]);
                            x &= x - 1;
                        }
                    }
                    int rc_ub = std::min(std::popcount(rmask), std::popcount(cmask));
                    if (static_cast<int>(cur.size()) + rc_ub > static_cast<int>(best.size())) {
                        expand(P_next, depth + 1);
                    }
                } else {
                    expand(P_next, depth + 1);
                }
            }
            cur.pop_back();
        }
    }

    int solve(std::vector<std::pair<int, int>>& out_set) {
        if (V == 0) {
            out_set.clear();
            return 0;
        }
        Bits P;
        P.clear(nw);
        for (int i = 0; i < V; ++i) P.set(i);
        expand(P, 0);

        out_set.clear();
        out_set.reserve(best.size());
        for (int v : best) {
            out_set.emplace_back(erow[v], ecol[v]);
        }
        std::sort(out_set.begin(), out_set.end());

        // Exact self-verification of returned isolation set
        for (size_t i = 0; i < out_set.size(); ++i) {
            int ri = out_set[i].first, ci = out_set[i].second;
            assert(mat[ri * n_cols + ci] == 1);
            for (size_t j = i + 1; j < out_set.size(); ++j) {
                int rj = out_set[j].first, cj = out_set[j].second;
                assert(ri != rj && ci != cj);
                assert(mat[ri * n_cols + cj] == 0 || mat[rj * n_cols + ci] == 0);
            }
        }
        return static_cast<int>(out_set.size());
    }

    // Enumerate ALL isolation sets of exact size target_k (up to max_sets stored; total_found counts all).
    void expand_all_k(Bits P, int depth, int target_k,
                      int max_sets, uint64_t& total_found,
                      std::vector<int>& flat_rows, std::vector<int>& flat_cols) {
        nodes++;
        const int cur_sz = static_cast<int>(cur.size());
        const int need = target_k - cur_sz;
        if (need == 0) {
            total_found++;
            if (static_cast<int>(total_found) <= max_sets) {
                for (int v : cur) {
                    flat_rows.push_back(erow[v]);
                    flat_cols.push_back(ecol[v]);
                }
            }
            return;
        }

        auto& ord = order_buf[depth];
        auto& col = color_buf[depth];
        ord.clear();
        col.clear();

        Bits avail = P;
        int color = 0;
        while (!avail.empty(nw)) {
            color++;
            Bits cand = avail;
            while (true) {
                int v = cand.first_bit(nw);
                if (v < 0) break;
                ord.push_back(v);
                col.push_back(color);
                avail.reset(v);
                cand.reset(v);
                const Bits& av = adj[v];
                for (int w = 0; w < nw; ++w) cand.w[w] &= ~av.w[w];
            }
        }

        const int m = static_cast<int>(ord.size());
        for (int i = m - 1; i >= 0; --i) {
            if (col[i] < need) return;
            int v = ord[i];
            P.reset(v);

            cur.push_back(v);
            if (need == 1) {
                total_found++;
                if (static_cast<int>(total_found) <= max_sets) {
                    for (int u : cur) {
                        flat_rows.push_back(erow[u]);
                        flat_cols.push_back(ecol[u]);
                    }
                }
            } else {
                Bits P_next;
                uint64_t any = 0;
                const Bits& av = adj[v];
                for (int w = 0; w < nw; ++w) {
                    uint64_t val = P.w[w] & av.w[w];
                    P_next.w[w] = val;
                    any |= val;
                }
                if (any) {
                    if (n_rows <= 64 && n_cols <= 64) {
                        uint64_t rmask = 0, cmask = 0;
                        for (int w = 0; w < nw; ++w) {
                            uint64_t x = P_next.w[w];
                            while (x) {
                                int b = (w << 6) + std::countr_zero(x);
                                rmask |= (uint64_t(1) << erow[b]);
                                cmask |= (uint64_t(1) << ecol[b]);
                                x &= x - 1;
                            }
                        }
                        int rc_ub = std::min(std::popcount(rmask), std::popcount(cmask));
                        if (rc_ub >= need - 1) {
                            expand_all_k(P_next, depth + 1, target_k, max_sets, total_found, flat_rows, flat_cols);
                        }
                    } else {
                        expand_all_k(P_next, depth + 1, target_k, max_sets, total_found, flat_rows, flat_cols);
                    }
                }
            }
            cur.pop_back();
        }
    }
};

} // namespace

extern "C" {

// Solve exact max isolation set.
// data: row-major rows*cols array of 0/1 bytes.
// out_rows, out_cols: buffers of length at least min(rows, cols).
// Returns exact size i(M), or -1 on error (e.g., too many 1-entries).
int solve_iso_exact(int rows, int cols, const uint8_t* data,
                    int* out_rows, int* out_cols, uint64_t* out_nodes) {
    int ones = 0;
    for (int i = 0; i < rows * cols; ++i) {
        if (data[i] > 1) return -2;
        ones += data[i];
    }
    if (ones > MAX_V) return -1;

    IsoSolver solver;
    solver.init(rows, cols, data);
    std::vector<std::pair<int, int>> res;
    int sz = solver.solve(res);
    if (out_rows && out_cols) {
        for (int i = 0; i < sz; ++i) {
            out_rows[i] = res[i].first;
            out_cols[i] = res[i].second;
        }
    }
    if (out_nodes) *out_nodes = solver.nodes;
    return sz;
}

// Enumerate all isolation sets of exact size target_k.
// Stores up to max_sets sets into out_rows and out_cols (each length max_sets * target_k).
// Writes total count found to *out_total_found (may exceed max_sets if truncated).
// Returns number of stored sets, or negative on error.
int enum_iso_k_exact(int rows, int cols, const uint8_t* data, int target_k,
                     int max_sets, int* out_rows, int* out_cols,
                     uint64_t* out_total_found) {
    if (target_k <= 0) {
        if (out_total_found) *out_total_found = 0;
        return 0;
    }
    int ones = 0;
    for (int i = 0; i < rows * cols; ++i) {
        if (data[i] > 1) return -2;
        ones += data[i];
    }
    if (ones > MAX_V) return -1;

    IsoSolver solver;
    solver.init(rows, cols, data);
    Bits P;
    P.clear(solver.nw);
    for (int i = 0; i < solver.V; ++i) P.set(i);

    uint64_t total_found = 0;
    std::vector<int> flat_r, flat_c;
    solver.expand_all_k(P, 0, target_k, max_sets, total_found, flat_r, flat_c);

    int stored = static_cast<int>(std::min<uint64_t>(total_found, max_sets));
    if (out_rows && out_cols && stored > 0) {
        std::memcpy(out_rows, flat_r.data(), sizeof(int) * stored * target_k);
        std::memcpy(out_cols, flat_c.data(), sizeof(int) * stored * target_k);
    }
    if (out_total_found) *out_total_found = total_found;
    return stored;
}

} // extern "C"

#ifdef ISO_CLI
int main() {
    int rows, cols;
    while (std::cin >> rows >> cols) {
        std::vector<uint8_t> data(rows * cols);
        for (int i = 0; i < rows * cols; ++i) {
            int x;
            std::cin >> x;
            data[i] = static_cast<uint8_t>(x);
        }
        std::vector<int> orows(std::min(rows, cols)), ocols(std::min(rows, cols));
        uint64_t nodes = 0;
        int sz = solve_iso_exact(rows, cols, data.data(), orows.data(), ocols.data(), &nodes);
        std::cout << sz << " " << nodes;
        for (int i = 0; i < sz; ++i) {
            std::cout << " " << orows[i] << "," << ocols[i];
        }
        std::cout << "\n";
    }
    return 0;
}
#endif
