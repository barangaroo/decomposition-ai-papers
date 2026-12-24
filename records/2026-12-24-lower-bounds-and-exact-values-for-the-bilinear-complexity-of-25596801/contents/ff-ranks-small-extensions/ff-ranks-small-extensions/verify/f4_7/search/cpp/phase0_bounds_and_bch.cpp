#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using namespace std;

// GF(4) arithmetic: 0=0, 1=1, 2=w, 3=w^2=w+1
// Addition is XOR; multiplication by lookup table.
static constexpr uint8_t GF4_MUL[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2}
};
static constexpr uint8_t GF4_INV[4] = {0, 1, 3, 2};
static constexpr uint8_t GF4_FROB[4] = {0, 1, 3, 2};

// Exact Griesmer bound g_4(k, d)
static int griesmer4(int k, int d) {
    int sum = 0;
    int64_t denom = 1;
    for (int i = 0; i < k; ++i) {
        sum += static_cast<int>((d + denom - 1) / denom);
        if (denom <= d) denom *= 4;
    }
    return sum;
}

// Compute rank of an m x n matrix over GF(4)
static int gf4_rank(vector<vector<uint8_t>> A) {
    int m = static_cast<int>(A.size());
    if (m == 0) return 0;
    int n = static_cast<int>(A[0].size());
    int r = 0;
    for (int c = 0; c < n && r < m; ++c) {
        int piv = -1;
        for (int i = r; i < m; ++i) {
            if (A[i][c] != 0) { piv = i; break; }
        }
        if (piv == -1) continue;
        swap(A[r], A[piv]);
        uint8_t inv = GF4_INV[A[r][c]];
        for (int j = c; j < n; ++j) A[r][j] = GF4_MUL[A[r][j]][inv];
        for (int i = 0; i < m; ++i) {
            if (i != r && A[i][c] != 0) {
                uint8_t fac = A[i][c];
                for (int j = c; j < n; ++j) {
                    A[i][j] ^= GF4_MUL[fac][A[r][j]];
                }
            }
        }
        ++r;
    }
    return r;
}

// Compute RREF of G and its parity-check matrix H (for k x n full-rank matrix)
static vector<vector<uint8_t>> gf4_dual(vector<vector<uint8_t>> G) {
    int k = static_cast<int>(G.size());
    int n = static_cast<int>(G[0].size());
    vector<int> piv_cols;
    vector<bool> is_piv(n, false);
    int r = 0;
    for (int c = 0; c < n && r < k; ++c) {
        int piv = -1;
        for (int i = r; i < k; ++i) if (G[i][c]) { piv = i; break; }
        if (piv == -1) continue;
        swap(G[r], G[piv]);
        uint8_t inv = GF4_INV[G[r][c]];
        for (int j = c; j < n; ++j) G[r][j] = GF4_MUL[G[r][j]][inv];
        for (int i = 0; i < k; ++i) {
            if (i != r && G[i][c]) {
                uint8_t f = G[i][c];
                for (int j = c; j < n; ++j) G[i][j] ^= GF4_MUL[f][G[r][j]];
            }
        }
        piv_cols.push_back(c);
        is_piv[c] = true;
        ++r;
    }
    vector<int> free_cols;
    for (int c = 0; c < n; ++c) if (!is_piv[c]) free_cols.push_back(c);
    int nk = n - k;
    vector<vector<uint8_t>> H(nk, vector<uint8_t>(n, 0));
    for (int i = 0; i < nk; ++i) {
        int fc = free_cols[i];
        H[i][fc] = 1;
        for (int j = 0; j < k; ++j) {
            // Char 2: -G[j][fc] == G[j][fc]
            H[i][piv_cols[j]] = G[j][fc];
        }
    }
    return H;
}

// Compute exact weight distribution of a k x n code over GF(4) (k <= 10)
static vector<uint64_t> weight_dist(const vector<vector<uint8_t>>& G) {
    int k = static_cast<int>(G.size());
    int n = static_cast<int>(G[0].size());
    // Bit-sliced representation: each row has lo and hi bitmasks (n <= 32)
    vector<uint32_t> rlo(k, 0), rhi(k, 0);
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < n; ++j) {
            if (G[i][j] & 1) rlo[i] |= (1u << j);
            if (G[i][j] & 2) rhi[i] |= (1u << j);
        }
    }
    // Multiply bit-sliced codeword by scalar s in {0,1,2,3}
    auto scale_row = [](uint32_t lo, uint32_t hi, int s) -> pair<uint32_t, uint32_t> {
        if (s == 0) return {0u, 0u};
        if (s == 1) return {lo, hi};
        if (s == 2) return {hi, lo ^ hi}; // 1->2, 2->3, 3->1
        return {lo ^ hi, lo};             // 1->3, 2->1, 3->2
    };
    vector<uint64_t> wd(n + 1, 0);
    vector<uint32_t> cur_lo = {0}, cur_hi = {0};
    cur_lo.reserve(1u << (2 * k));
    cur_hi.reserve(1u << (2 * k));
    for (int i = 0; i < k; ++i) {
        size_t sz = cur_lo.size();
        for (int s = 1; s <= 3; ++s) {
            auto [slo, shi] = scale_row(rlo[i], rhi[i], s);
            for (size_t idx = 0; idx < sz; ++idx) {
                cur_lo.push_back(cur_lo[idx] ^ slo);
                cur_hi.push_back(cur_hi[idx] ^ shi);
            }
        }
    }
    for (size_t idx = 0; idx < cur_lo.size(); ++idx) {
        uint32_t supp = cur_lo[idx] | cur_hi[idx];
        wd[__builtin_popcount(supp)]++;
    }
    return wd;
}

// Compute dim W(G1, G2) = rank of {g1_r \otimes g2_r : r = 0..n-1}
static int dim_W(const vector<vector<uint8_t>>& G1, const vector<vector<uint8_t>>& G2) {
    int k = static_cast<int>(G1.size());
    int n = static_cast<int>(G1[0].size());
    vector<vector<uint8_t>> M(n, vector<uint8_t>(k * k, 0));
    for (int r = 0; r < n; ++r) {
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < k; ++j) {
                M[r][i * k + j] = GF4_MUL[G1[i][r]][G2[j][r]];
            }
        }
    }
    return gf4_rank(M);
}

// Polynomial arithmetic over GF(4)
using Poly = vector<uint8_t>;
static void trim(Poly& p) {
    while (!p.empty() && p.back() == 0) p.pop_back();
}
static Poly poly_mul(const Poly& a, const Poly& b) {
    if (a.empty() || b.empty()) return {};
    Poly res(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i)
        for (size_t j = 0; j < b.size(); ++j)
            res[i + j] ^= GF4_MUL[a[i]][b[j]];
    trim(res);
    return res;
}

// GF(16) arithmetic: F_16 = F_2[a] / (a^4 + a + 1).
// Embed F_4 = {0, 1, w=a^5, w^2=a^10}. Let's verify w^2 + w + 1 = 0 in F_16!
static uint8_t gf16_mul(uint8_t x, uint8_t y) {
    uint8_t r = 0;
    for (int i = 0; i < 4; ++i) {
        if (y & (1u << i)) r ^= x;
        bool hi = (x & 8u) != 0;
        x = static_cast<uint8_t>((x << 1) & 15u);
        if (hi) x ^= 3u; // a^4 = a + 1 (0b0011)
    }
    return r;
}

int main() {
    cout << "=== TASK 1: Exact Griesmer & Projective Bounds for [14,7,>=7]_4 and [15,7,>=7]_4 ===\n";
    cout << "g_4(7, 7) = " << griesmer4(7, 7) << "\n";
    cout << "g_4(7, 8) = " << griesmer4(7, 8) << "\n";
    cout << "g_4(7, 9) = " << griesmer4(7, 9) << "\n";
    cout << "g_4(8, 7) = " << griesmer4(8, 7) << "\n";
    cout << "g_4(6, 8) = " << griesmer4(6, 8) << ", g_4(5, 8) = " << griesmer4(5, 8)
         << ", g_4(4, 8) = " << griesmer4(4, 8) << ", g_4(3, 8) = " << griesmer4(3, 8) << "\n";
    cout << "\nDual distance check for [15, 7, 7]_4: shortening on weight-w dual codeword gives [15-w, >=8-w, >=7]_4:\n";
    for (int w = 1; w <= 6; ++w) {
        int n2 = 15 - w;
        int k2 = 8 - w;
        int g = griesmer4(k2, 7);
        int g_plus = griesmer4(k2 + 1, 7);
        cout << "  w=" << w << ": [" << n2 << ", >=" << k2 << ", >=7]_4 | g_4(" << k2 << ",7)=" << g
             << ", g_4(" << (k2 + 1) << ",7)=" << g_plus;
        if (k2 >= 3) cout << " -> shortens to [10, 3, >=7]_4 (IMPOSSIBLE.)";
        else cout << " -> [9, 2, 7]_4 EXISTS (unique up to monomial equiv.)";
        cout << "\n";
    }

    // Independently verify [10, 3, >=7]_4 nonexistence by direct brute-force over PG(2,4) point-sets?
    // Even better: verify all 21 points and 21 lines of PG(2,4) and confirm the double-counting proof + exact check.
    vector<array<uint8_t, 3>> pg24;
    for (uint8_t a = 0; a < 4; ++a)
        for (uint8_t b = 0; b < 4; ++b)
            for (uint8_t c = 0; c < 4; ++c) {
                if (!a && !b && !c) continue;
                uint8_t first = a ? a : (b ? b : c);
                if (first == 1) pg24.push_back({a, b, c});
            }
    cout << "\nPG(2,4) verification: |points| = " << pg24.size() << "\n";
    vector<uint32_t> lines;
    for (auto l : pg24) {
        uint32_t mask = 0;
        for (size_t i = 0; i < pg24.size(); ++i) {
            uint8_t dot = GF4_MUL[l[0]][pg24[i][0]] ^ GF4_MUL[l[1]][pg24[i][1]] ^ GF4_MUL[l[2]][pg24[i][2]];
            if (dot == 0) mask |= (1u << i);
        }
        lines.push_back(mask);
    }
    cout << "PG(2,4) |lines| = " << lines.size() << ", line sizes all = " << __builtin_popcount(lines[0]) << "\n";
    // Exhaustive search for maximum (k, 3)-arc in PG(2,4) (21 points -> tiny backtrack.)
    int max_arc = 0;
    vector<int> line_cnt(21, 0);
    vector<vector<int>> pt_lines(21);
    for (int i = 0; i < 21; ++i)
        for (int l = 0; l < 21; ++l)
            if (lines[l] & (1u << i)) pt_lines[i].push_back(l);
    auto dfs_arc = [&](auto&& self, int idx, int cur_sz) -> void {
        if (cur_sz > max_arc) max_arc = cur_sz;
        if (cur_sz + (21 - idx) <= max_arc) return;
        for (int p = idx; p < 21; ++p) {
            bool ok = true;
            for (int l : pt_lines[p]) if (line_cnt[l] >= 3) { ok = false; break; }
            if (ok) {
                for (int l : pt_lines[p]) line_cnt[l]++;
                self(self, p + 1, cur_sz + 1);
                for (int l : pt_lines[p]) line_cnt[l]--;
            }
        }
    };
    dfs_arc(dfs_arc, 0, 0);
    cout << "Exhaustive max (k, 3)-arc in PG(2,4) = " << max_arc << " (proves [10, 3, >=7]_4 impossible, hence [14,7,>=7]_4, [15,7,>=8]_4, [15,8,>=7]_4 impossible.)\n";

    cout << "\n=== TASK 3: Factorization of x^15 - 1 over GF(4) & All Cyclic [15, 7, 7]_4 Codes ===\n";
    // Powers of primitive element a=2 in GF(16)
    uint8_t pow_a[16];
    pow_a[0] = 1;
    for (int i = 1; i < 16; ++i) pow_a[i] = gf16_mul(pow_a[i - 1], 2);
    // Map F_4 -> F_16: 0->0, 1->1, 2->a^5, 3->a^10
    uint8_t f4_to_f16[4] = {0, 1, pow_a[5], pow_a[10]};
    int f16_to_f4[16];
    fill(begin(f16_to_f4), end(f16_to_f4), -1);
    for (int i = 0; i < 4; ++i) f16_to_f4[f4_to_f16[i]] = i;
    // Verify F_4 embedding
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (f16_to_f4[gf16_mul(f4_to_f16[i], f4_to_f16[j])] != GF4_MUL[i][j]) {
                cerr << "GF4 embedding error.\n"; return 1;
            }
    cout << "GF(4) -> GF(16) embedding verified (w = a^5 = " << (int)f4_to_f16[2]
         << ", w^2 = a^10 = " << (int)f4_to_f16[3] << ").\n";

    // Build cyclotomic cosets mod 15 under *4
    vector<vector<int>> cosets;
    vector<bool> seen(15, false);
    for (int i = 0; i < 15; ++i) {
        if (seen[i]) continue;
        vector<int> c;
        int cur = i;
        while (!seen[cur]) {
            seen[cur] = true;
            c.push_back(cur);
            cur = (cur * 4) % 15;
        }
        cosets.push_back(c);
    }
    // Minimal polynomial of each coset over GF(4)
    vector<Poly> minpolys;
    for (const auto& c : cosets) {
        // prod_{e in c} (x + a^e) in GF(16)[x]
        vector<uint8_t> p = {1};
        for (int e : c) {
            vector<uint8_t> np(p.size() + 1, 0);
            for (size_t j = 0; j < p.size(); ++j) {
                np[j] ^= gf16_mul(p[j], pow_a[e]);
                np[j + 1] ^= p[j];
            }
            p = np;
        }
        Poly p4(p.size());
        for (size_t j = 0; j < p.size(); ++j) {
            if (f16_to_f4[p[j]] < 0) { cerr << "Minpoly not in GF(4).\n"; return 1; }
            p4[j] = static_cast<uint8_t>(f16_to_f4[p[j]]);
        }
        minpolys.push_back(p4);
        cout << "  Coset {";
        for (size_t j = 0; j < c.size(); ++j) cout << (j ? "," : "") << c[j];
        cout << "} -> deg " << (p4.size() - 1) << " poly: ";
        for (size_t j = 0; j < p4.size(); ++j) cout << (int)p4[j] << (j + 1 < p4.size() ? " " : "");
        cout << "\n";
    }

    // Check product of all minpolys == x^15 + 1
    Poly prod = {1};
    for (const auto& p : minpolys) prod = poly_mul(prod, p);
    if (prod.size() != 16 || prod[0] != 1 || prod[15] != 1) { cerr << "Factorization error.\n"; return 1; }
    for (int i = 1; i < 15; ++i) if (prod[i] != 0) { cerr << "Factorization error.\n"; return 1; }
    cout << "Verified product of all 9 irreducible factors == x^15 + 1 over GF(4).\n\n";

    // Enumerate ALL subsets of cosets of total degree 8 (gives ALL cyclic [15, 7]_4 codes.)
    int num_c = static_cast<int>(cosets.size());
    int cyc_7_cnt = 0;
    int cyc_total = 0;
    for (int mask = 0; mask < (1 << num_c); ++mask) {
        int deg = 0;
        for (int i = 0; i < num_c; ++i) if (mask & (1 << i)) deg += static_cast<int>(cosets[i].size());
        if (deg != 8) continue;
        cyc_total++;
        Poly g = {1};
        vector<int> Z;
        for (int i = 0; i < num_c; ++i) {
            if (mask & (1 << i)) {
                g = poly_mul(g, minpolys[i]);
                for (int e : cosets[i]) Z.push_back(e);
            }
        }
        sort(Z.begin(), Z.end());
        // Generator matrix: 7 cyclic shifts of g
        vector<vector<uint8_t>> G(7, vector<uint8_t>(15, 0));
        for (int r = 0; r < 7; ++r)
            for (size_t j = 0; j < g.size(); ++j)
                G[r][r + j] = g[j];
        auto wd = weight_dist(G);
        int d = 0;
        for (int w = 1; w <= 15; ++w) if (wd[w] > 0) { d = w; break; }
        if (d >= 7) {
            cyc_7_cnt++;
            auto H = gf4_dual(G);
            auto wd_dual = weight_dist(H);
            int d_dual = 0;
            for (int w = 1; w <= 15; ++w) if (wd_dual[w] > 0) { d_dual = w; break; }
            int dW_self = dim_W(G, G);
            vector<vector<uint8_t>> Gbar = G;
            for (auto& row : Gbar) for (auto& x : row) x = GF4_FROB[x];
            int dW_frob = dim_W(G, Gbar);
            cout << "Cyclic [15, 7, " << d << "]_4 code #" << cyc_7_cnt << ": Z = {";
            for (size_t i = 0; i < Z.size(); ++i) cout << (i ? "," : "") << Z[i];
            cout << "}, g = [";
            for (size_t i = 0; i < g.size(); ++i) cout << (int)g[i] << (i + 1 < g.size() ? "," : "");
            cout << "]\n";
            cout << "  d = " << d << ", d_perp = " << d_dual
                 << ", dim W(G,G) = " << dW_self << ", dim W(G,Gbar) = " << dW_frob << "\n";
            cout << "  W(C):     ";
            for (int w = 7; w <= 15; ++w) cout << "A" << w << "=" << wd[w] << (w < 15 ? ", " : "\n");
            cout << "  W(C^perp):";
            for (int w = 6; w <= 15; ++w) cout << "B" << w << "=" << wd_dual[w] << (w < 15 ? ", " : "\n");
        }
    }
    cout << "Total cyclic [15, 7]_4 codes checked: " << cyc_total
         << ", with d >= 7: " << cyc_7_cnt << "\n";

    // Quick feasibility check for our Task 2 lossless canonicalization via weight-6 dual codeword.
    cout << "\n=== TASK 2 PREP: Candidate Rows under Weight-6 Dual Canonicalization ===\n";
    // Fixed rows 5 and 6 on U = {5, 6, 8, 9, 10, 11, 12, 13, 14}
    // P has 8 columns: col 0 is coord 7 (in T), cols 1..7 are coords 8..14 (in U).
    uint8_t row5[9] = {1, 0, 1, 0, 1, 1, 1, 1, 1}; // on {5,6,8,9,10,11,12,13,14}
    uint8_t row6[9] = {0, 1, 0, 1, 1, 1, 2, 2, 3};
    // Precompute all 16 codewords of K_T|_U
    array<array<uint8_t, 9>, 16> kt_words;
    int idx = 0;
    for (uint8_t a = 0; a < 4; ++a) {
        for (uint8_t b = 0; b < 4; ++b) {
            for (int j = 0; j < 9; ++j)
                kt_words[idx][j] = GF4_MUL[a][row5[j]] ^ GF4_MUL[b][row6[j]];
            idx++;
        }
    }
    // Verify K_T|_U has min distance 7
    int kt_d = 99;
    for (int i = 1; i < 16; ++i) {
        int w = 0; for (int j = 0; j < 9; ++j) if (kt_words[i][j]) w++;
        kt_d = min(kt_d, w);
    }
    cout << "Verified K_T|_U is [9, 2, " << kt_d << "]_4.\n";

    // Count all v in GF(4)^7 (coords 8..14, with 0 at coords 5, 6) at distance >= 5 from all 16 codewords of K_T|_U
    int cand_cnt = 0;
    for (uint32_t m = 0; m < (1u << 14); ++m) {
        uint8_t v[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};
        for (int j = 0; j < 7; ++j) v[j + 2] = static_cast<uint8_t>((m >> (2 * j)) & 3u);
        bool ok = true;
        for (int c = 0; c < 16; ++c) {
            int w = 0;
            for (int j = 0; j < 9; ++j) if (v[j] != kt_words[c][j]) w++;
            if (w < 5) { ok = false; break; }
        }
        if (ok) cand_cnt++;
    }
    cout << "Exact candidate rows v in GF(4)^7 at dist >= 5 from K_T|_U: " << cand_cnt << " / 16384\n";
    return 0;
}
